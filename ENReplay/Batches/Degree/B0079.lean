module
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCompact.Counts3Part000
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P001
public import ENReplay.Keys.P002
public import ENReplay.Keys.P003
public import ENReplay.Keys.P004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
public import ENReplay.Keys.P010
public import ENReplay.Keys.P011
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P014
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P022
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059
public import ENReplay.Keys.P009
public import ENReplay.Keys.P020
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows05056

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
  source := 133462
  destination := 6821
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 133494
  destination := 6830
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 134486
  destination := 6892
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 134518
  destination := 7086
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 149846
  destination := 39526
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 149878
  destination := 39534
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 150870
  destination := 39658
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 150902
  destination := 39662
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 657750
  destination := 43814
  witness := ⟨#[0, 4, 3, 2, 1, 6, 5], #[0, 4, 3, 2, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 657782
  destination := 43821
  witness := ⟨#[0, 5, 1, 4, 2, 6, 3], #[0, 2, 4, 6, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 658774
  destination := 43884
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 658806
  destination := 43885
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 674134
  destination := 43889
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 674166
  destination := 43891
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 675158
  destination := 44012
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 675190
  destination := 44013
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1182038
  destination := 43888
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1182070
  destination := 44008
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1183062
  destination := 43892
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1183094
  destination := 44010
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1198422
  destination := 44460
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1198454
  destination := 44461
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1199446
  destination := 44462
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1199478
  destination := 44463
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
  level := 5
  source := 526678
  destination := 6826
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 526710
  destination := 6841
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 527702
  destination := 39537
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 527734
  destination := 39541
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 543062
  destination := 7089
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 543094
  destination := 7093
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 544086
  destination := 39665
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 544118
  destination := 39667
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1575254
  destination := 44337
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1575286
  destination := 44339
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1576278
  destination := 44466
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1576310
  destination := 44467
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1591638
  destination := 44341
  witness := ⟨#[1, 5, 0, 6, 2, 4, 3], #[2, 0, 4, 6, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1591670
  destination := 44403
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1592662
  destination := 44470
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1592694
  destination := 44471
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1050966
  destination := 39524
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1050998
  destination := 41954
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1051990
  destination := 39540
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1052022
  destination := 41958
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1067350
  destination := 42101
  witness := ⟨#[1, 3, 0, 6, 4, 2, 5], #[2, 0, 5, 1, 4, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1067382
  destination := 42221
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1068374
  destination := 43878
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1068406
  destination := 44006
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 1
  source := 7
  destination := 7
  witness := ⟨#[0, 2, 1], #[0, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 2
  source := 27
  destination := 15
  witness := ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 2
  source := 59
  destination := 31
  witness := ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 1
  source := 7
  destination := 7
  witness := ⟨#[0, 1, 2], #[0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 2
  source := 47
  destination := 31
  witness := ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 3
  source := 279
  destination := 59
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 3
  source := 287
  destination := 63
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 3
  source := 343
  destination := 187
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 3
  source := 351
  destination := 191
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 3
  source := 791
  destination := 221
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 3
  source := 799
  destination := 223
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 3
  source := 855
  destination := 254
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 3
  source := 863
  destination := 255
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 3
  source := 535
  destination := 185
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 3
  source := 543
  destination := 207
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 3
  source := 599
  destination := 221
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 3
  source := 607
  destination := 223
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 3
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 3
  source := 95
  destination := 63
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 3
  source := 87
  destination := 59
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 3
  source := 185
  destination := 185
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 8809
  destination := 694
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 8825
  destination := 762
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 9065
  destination := 923
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 9081
  destination := 1781
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 10857
  destination := 1780
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 10873
  destination := 1788
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 11113
  destination := 5873
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 11129
  destination := 5875
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 25193
  destination := 1881
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 25209
  destination := 5941
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 25449
  destination := 1885
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 25465
  destination := 5943
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 27241
  destination := 5948
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 27257
  destination := 5949
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 27497
  destination := 5950
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 27513
  destination := 5951
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 633
  destination := 633
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 889
  destination := 761
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 4
  source := 2681
  destination := 762
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 4
  source := 2937
  destination := 1781
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 4
  source := 17017
  destination := 5907
  witness := ⟨#[2, 0, 1, 5, 3, 4], #[1, 2, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 4
  source := 17273
  destination := 5911
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 4
  source := 19065
  destination := 5941
  witness := ⟨#[2, 1, 0, 5, 4, 3], #[2, 1, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 4
  source := 19321
  destination := 5943
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 4
  source := 873
  destination := 663
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 4
  source := 2921
  destination := 923
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 4
  source := 17257
  destination := 926
  witness := ⟨#[4, 0, 2, 3, 1, 5], #[1, 4, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 4
  source := 19305
  destination := 1885
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 4
  source := 2665
  destination := 694
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 4
  source := 19049
  destination := 1881
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 4
  source := 17001
  destination := 760
  witness := ⟨#[4, 1, 2, 3, 0, 5], #[4, 1, 2, 3, 0, 5]⟩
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
  source := 543
  destination := 207
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-45909) 33554432, #[(⟨6, 694, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6821, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05132, maskMove0), (EN.Certificate.SharedKeys.v17928, maskMove1), (EN.Certificate.SharedKeys.v18124, maskMove2), (EN.Certificate.SharedKeys.v18447, maskMove3), (EN.Certificate.SharedKeys.v18863, maskMove4), (EN.Certificate.SharedKeys.v21833, maskMove5), (EN.Certificate.SharedKeys.v21969, maskMove6), (EN.Certificate.SharedKeys.v22534, maskMove7), (EN.Certificate.SharedKeys.v22591, maskMove8), (EN.Certificate.SharedKeys.v25623, maskMove9), (EN.Certificate.SharedKeys.v25681, maskMove10), (EN.Certificate.SharedKeys.v25843, maskMove11), (EN.Certificate.SharedKeys.v25890, maskMove12), (EN.Certificate.SharedKeys.v25998, maskMove13), (EN.Certificate.SharedKeys.v26042, maskMove14), (EN.Certificate.SharedKeys.v26735, maskMove15), (EN.Certificate.SharedKeys.v26801, maskMove16), (EN.Certificate.SharedKeys.v25965, maskMove17), (EN.Certificate.SharedKeys.v26508, maskMove18), (EN.Certificate.SharedKeys.v26079, maskMove19), (EN.Certificate.SharedKeys.v26618, maskMove20), (EN.Certificate.SharedKeys.v28088, maskMove21), (EN.Certificate.SharedKeys.v28122, maskMove22), (EN.Certificate.SharedKeys.v28178, maskMove23), (EN.Certificate.SharedKeys.v28244, maskMove24), (EN.Certificate.SharedKeys.v28466, maskMove25), (EN.Certificate.SharedKeys.v28521, maskMove26), (EN.Certificate.SharedKeys.v28576, maskMove27), (EN.Certificate.SharedKeys.v28642, maskMove28), (EN.Certificate.SharedKeys.v28697, maskMove29), (EN.Certificate.SharedKeys.v28763, maskMove30), (EN.Certificate.SharedKeys.v28829, maskMove31), (EN.Certificate.SharedKeys.v28907, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (264605) 8388608, #[(⟨6, 694, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6826, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05131, maskMove0), (EN.Certificate.SharedKeys.v18000, maskMove33), (EN.Certificate.SharedKeys.v18235, maskMove34), (EN.Certificate.SharedKeys.v22061, maskMove35), (EN.Certificate.SharedKeys.v22203, maskMove36), (EN.Certificate.SharedKeys.v18948, maskMove37), (EN.Certificate.SharedKeys.v19076, maskMove38), (EN.Certificate.SharedKeys.v22690, maskMove39), (EN.Certificate.SharedKeys.v22780, maskMove40), (EN.Certificate.SharedKeys.v25623, maskMove9), (EN.Certificate.SharedKeys.v25681, maskMove10), (EN.Certificate.SharedKeys.v25843, maskMove11), (EN.Certificate.SharedKeys.v25890, maskMove12), (EN.Certificate.SharedKeys.v25998, maskMove13), (EN.Certificate.SharedKeys.v26042, maskMove14), (EN.Certificate.SharedKeys.v26735, maskMove15), (EN.Certificate.SharedKeys.v26801, maskMove16), (EN.Certificate.SharedKeys.v27414, maskMove41), (EN.Certificate.SharedKeys.v27434, maskMove42), (EN.Certificate.SharedKeys.v28271, maskMove43), (EN.Certificate.SharedKeys.v28302, maskMove44), (EN.Certificate.SharedKeys.v27502, maskMove45), (EN.Certificate.SharedKeys.v27743, maskMove46), (EN.Certificate.SharedKeys.v28355, maskMove47), (EN.Certificate.SharedKeys.v28421, maskMove48), (EN.Certificate.SharedKeys.v28466, maskMove25), (EN.Certificate.SharedKeys.v28521, maskMove26), (EN.Certificate.SharedKeys.v28576, maskMove27), (EN.Certificate.SharedKeys.v28642, maskMove28), (EN.Certificate.SharedKeys.v28697, maskMove29), (EN.Certificate.SharedKeys.v28763, maskMove30), (EN.Certificate.SharedKeys.v28829, maskMove31), (EN.Certificate.SharedKeys.v28907, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex4 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (265637) 8388608, #[(⟨6, 694, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39524, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05130, maskMove0), (EN.Certificate.SharedKeys.v21795, maskMove49), (EN.Certificate.SharedKeys.v24156, maskMove50), (EN.Certificate.SharedKeys.v22164, maskMove51), (EN.Certificate.SharedKeys.v24223, maskMove52), (EN.Certificate.SharedKeys.v24512, maskMove53), (EN.Certificate.SharedKeys.v24739, maskMove54), (EN.Certificate.SharedKeys.v25758, maskMove55), (EN.Certificate.SharedKeys.v26440, maskMove56), (EN.Certificate.SharedKeys.v25965, maskMove17), (EN.Certificate.SharedKeys.v26508, maskMove18), (EN.Certificate.SharedKeys.v26079, maskMove19), (EN.Certificate.SharedKeys.v26618, maskMove20), (EN.Certificate.SharedKeys.v28088, maskMove21), (EN.Certificate.SharedKeys.v28122, maskMove22), (EN.Certificate.SharedKeys.v28178, maskMove23), (EN.Certificate.SharedKeys.v28244, maskMove24), (EN.Certificate.SharedKeys.v27414, maskMove41), (EN.Certificate.SharedKeys.v27434, maskMove42), (EN.Certificate.SharedKeys.v28271, maskMove43), (EN.Certificate.SharedKeys.v28302, maskMove44), (EN.Certificate.SharedKeys.v27502, maskMove45), (EN.Certificate.SharedKeys.v27743, maskMove46), (EN.Certificate.SharedKeys.v28355, maskMove47), (EN.Certificate.SharedKeys.v28421, maskMove48), (EN.Certificate.SharedKeys.v28466, maskMove25), (EN.Certificate.SharedKeys.v28521, maskMove26), (EN.Certificate.SharedKeys.v28576, maskMove27), (EN.Certificate.SharedKeys.v28642, maskMove28), (EN.Certificate.SharedKeys.v28697, maskMove29), (EN.Certificate.SharedKeys.v28763, maskMove30), (EN.Certificate.SharedKeys.v28829, maskMove31), (EN.Certificate.SharedKeys.v28907, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex5 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 2), #[0, 1, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-153277) 33554432, #[(⟨3, 7, 0, 1, #[0, 1, 1]⟩, 1), (⟨3, 7, 0, 1, #[0, 1, 2]⟩, -1), (⟨4, 15, 0, 3, #[1, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 3, #[1, 1, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[0, 1, 1, 0]⟩, -1), (⟨4, 63, 0, 1, #[0, 1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00097, maskMove57), (EN.Certificate.SharedKeys.v00386, maskMove58), (EN.Certificate.SharedKeys.v00553, maskMove59), (EN.Certificate.SharedKeys.v00654, maskMove60), (EN.Certificate.SharedKeys.v00703, maskMove61)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-153277) 33554432, #[(⟨3, 7, 0, 1, #[0, 1, 1]⟩, 1), (⟨3, 7, 0, 1, #[0, 1, 2]⟩, -1), (⟨4, 15, 0, 3, #[1, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 3, #[1, 1, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[0, 1, 1, 0]⟩, -1), (⟨4, 63, 0, 1, #[0, 1, 1, 0]⟩, -1)]⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 2), #[0, 1, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-588451) 2097152, #[(⟨3, 7, 0, 1, #[0, 1, 1]⟩, 1), (⟨3, 7, 0, 1, #[1, 1, 1]⟩, -1), (⟨4, 15, 0, 1, #[0, 1, 1, 0]⟩, -1), (⟨4, 31, 0, 1, #[0, 1, 1, 0]⟩, -2), (⟨4, 63, 0, 1, #[0, 1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00104, maskMove62), (EN.Certificate.SharedKeys.v00314, maskMove63), (EN.Certificate.SharedKeys.v00553, maskMove59), (EN.Certificate.SharedKeys.v00553, maskMove64), (EN.Certificate.SharedKeys.v00703, maskMove61)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-2085823) 67108864, #[(⟨4, 15, 0, 3, #[0, 0, 1, 1]⟩, 1), (⟨4, 15, 0, 3, #[0, 0, 2, 1]⟩, -1), (⟨5, 59, 1, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 221, 3, 6, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 63, 1, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 187, 0, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 191, 0, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00371, maskMove63), (EN.Certificate.SharedKeys.v01212, maskMove65), (EN.Certificate.SharedKeys.v01589, maskMove66), (EN.Certificate.SharedKeys.v02093, maskMove67), (EN.Certificate.SharedKeys.v02331, maskMove68), (EN.Certificate.SharedKeys.v02747, maskMove69), (EN.Certificate.SharedKeys.v03007, maskMove70), (EN.Certificate.SharedKeys.v03201, maskMove71), (EN.Certificate.SharedKeys.v03447, maskMove72)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-881069) 33554432, #[(⟨4, 15, 0, 3, #[0, 0, 1, 1]⟩, 1), (⟨4, 15, 0, 3, #[0, 0, 1, 2]⟩, -1), (⟨5, 185, 4, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 3, 6, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 207, 0, 6, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 221, 0, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 0, 6, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00369, maskMove63), (EN.Certificate.SharedKeys.v02008, maskMove73), (EN.Certificate.SharedKeys.v02465, maskMove74), (EN.Certificate.SharedKeys.v02593, maskMove75), (EN.Certificate.SharedKeys.v02886, maskMove76), (EN.Certificate.SharedKeys.v02747, maskMove69), (EN.Certificate.SharedKeys.v03007, maskMove70), (EN.Certificate.SharedKeys.v03201, maskMove71), (EN.Certificate.SharedKeys.v03447, maskMove72)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-457279) 16777216, #[(⟨4, 15, 0, 3, #[0, 0, 1, 1]⟩, 1), (⟨4, 15, 0, 3, #[1, 0, 1, 1]⟩, -1), (⟨5, 31, 0, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 63, 1, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 207, 0, 6, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 63, 0, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 191, 0, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 223, 0, 6, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00387, maskMove63), (EN.Certificate.SharedKeys.v00930, maskMove77), (EN.Certificate.SharedKeys.v01506, maskMove78), (EN.Certificate.SharedKeys.v01589, maskMove66), (EN.Certificate.SharedKeys.v02331, maskMove68), (EN.Certificate.SharedKeys.v02465, maskMove74), (EN.Certificate.SharedKeys.v02886, maskMove76), (EN.Certificate.SharedKeys.v03007, maskMove70), (EN.Certificate.SharedKeys.v03447, maskMove72)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-109577) 67108864, #[(⟨4, 15, 0, 3, #[0, 0, 1, 1]⟩, 1), (⟨4, 15, 0, 3, #[0, 1, 1, 1]⟩, -1), (⟨5, 59, 0, 1, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 187, 0, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 221, 0, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 63, 0, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 191, 0, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 223, 0, 6, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00377, maskMove63), (EN.Certificate.SharedKeys.v01128, maskMove79), (EN.Certificate.SharedKeys.v01506, maskMove78), (EN.Certificate.SharedKeys.v02093, maskMove67), (EN.Certificate.SharedKeys.v02331, maskMove68), (EN.Certificate.SharedKeys.v02593, maskMove75), (EN.Certificate.SharedKeys.v02886, maskMove76), (EN.Certificate.SharedKeys.v03201, maskMove71), (EN.Certificate.SharedKeys.v03447, maskMove72)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨185, (1, 2), (2, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-1131123) 67108864, #[(⟨5, 185, 4, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 185, 4, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 694, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 7, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1780, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1788, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5873, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 6, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 9, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5950, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 9, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01996, maskMove80), (EN.Certificate.SharedKeys.v05142, maskMove81), (EN.Certificate.SharedKeys.v06380, maskMove82), (EN.Certificate.SharedKeys.v07173, maskMove83), (EN.Certificate.SharedKeys.v08884, maskMove84), (EN.Certificate.SharedKeys.v08606, maskMove85), (EN.Certificate.SharedKeys.v09151, maskMove86), (EN.Certificate.SharedKeys.v11997, maskMove87), (EN.Certificate.SharedKeys.v12127, maskMove88), (EN.Certificate.SharedKeys.v09585, maskMove89), (EN.Certificate.SharedKeys.v12577, maskMove90), (EN.Certificate.SharedKeys.v09965, maskMove91), (EN.Certificate.SharedKeys.v12722, maskMove92), (EN.Certificate.SharedKeys.v12791, maskMove93), (EN.Certificate.SharedKeys.v13019, maskMove94), (EN.Certificate.SharedKeys.v13100, maskMove95), (EN.Certificate.SharedKeys.v13378, maskMove96)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨185, (1, 2), (2, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-291847) 16777216, #[(⟨5, 185, 4, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 185, 4, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 633, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 7, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1788, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 6, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5907, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5941, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 9, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 9, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02008, maskMove80), (EN.Certificate.SharedKeys.v04551, maskMove97), (EN.Certificate.SharedKeys.v06185, maskMove98), (EN.Certificate.SharedKeys.v06343, maskMove99), (EN.Certificate.SharedKeys.v08833, maskMove100), (EN.Certificate.SharedKeys.v06380, maskMove82), (EN.Certificate.SharedKeys.v08884, maskMove84), (EN.Certificate.SharedKeys.v09151, maskMove86), (EN.Certificate.SharedKeys.v12127, maskMove88), (EN.Certificate.SharedKeys.v12304, maskMove101), (EN.Certificate.SharedKeys.v12354, maskMove102), (EN.Certificate.SharedKeys.v12529, maskMove103), (EN.Certificate.SharedKeys.v12622, maskMove104), (EN.Certificate.SharedKeys.v12577, maskMove90), (EN.Certificate.SharedKeys.v12722, maskMove92), (EN.Certificate.SharedKeys.v13019, maskMove94), (EN.Certificate.SharedKeys.v13378, maskMove96)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨185, (1, 2), (2, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (176581) 33554432, #[(⟨5, 185, 4, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 185, 4, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 663, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 923, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 7, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5873, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 5, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 6, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 926, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 9, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02003, maskMove80), (EN.Certificate.SharedKeys.v04812, maskMove105), (EN.Certificate.SharedKeys.v06185, maskMove98), (EN.Certificate.SharedKeys.v07118, maskMove106), (EN.Certificate.SharedKeys.v08833, maskMove100), (EN.Certificate.SharedKeys.v07173, maskMove83), (EN.Certificate.SharedKeys.v08884, maskMove84), (EN.Certificate.SharedKeys.v11997, maskMove87), (EN.Certificate.SharedKeys.v12127, maskMove88), (EN.Certificate.SharedKeys.v07242, maskMove107), (EN.Certificate.SharedKeys.v12354, maskMove102), (EN.Certificate.SharedKeys.v09835, maskMove108), (EN.Certificate.SharedKeys.v12622, maskMove104), (EN.Certificate.SharedKeys.v09965, maskMove91), (EN.Certificate.SharedKeys.v12722, maskMove92), (EN.Certificate.SharedKeys.v13100, maskMove95), (EN.Certificate.SharedKeys.v13378, maskMove96)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨185, (1, 2), (2, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-14361) 16777216, #[(⟨5, 185, 4, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 185, 4, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 694, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1780, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1788, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5873, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 5, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 6, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 9, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 9, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01999, maskMove80), (EN.Certificate.SharedKeys.v05076, maskMove109), (EN.Certificate.SharedKeys.v06343, maskMove99), (EN.Certificate.SharedKeys.v07118, maskMove106), (EN.Certificate.SharedKeys.v08833, maskMove100), (EN.Certificate.SharedKeys.v08606, maskMove85), (EN.Certificate.SharedKeys.v09151, maskMove86), (EN.Certificate.SharedKeys.v11997, maskMove87), (EN.Certificate.SharedKeys.v12127, maskMove88), (EN.Certificate.SharedKeys.v09521, maskMove110), (EN.Certificate.SharedKeys.v12529, maskMove103), (EN.Certificate.SharedKeys.v09835, maskMove108), (EN.Certificate.SharedKeys.v12622, maskMove104), (EN.Certificate.SharedKeys.v12791, maskMove93), (EN.Certificate.SharedKeys.v13019, maskMove94), (EN.Certificate.SharedKeys.v13100, maskMove95), (EN.Certificate.SharedKeys.v13378, maskMove96)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨185, (1, 2), (2, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (19147) 8388608, #[(⟨5, 185, 4, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 185, 4, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 760, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5941, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 9, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 9, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01995, maskMove80), (EN.Certificate.SharedKeys.v06047, maskMove111), (EN.Certificate.SharedKeys.v12304, maskMove101), (EN.Certificate.SharedKeys.v07242, maskMove107), (EN.Certificate.SharedKeys.v12354, maskMove102), (EN.Certificate.SharedKeys.v09521, maskMove110), (EN.Certificate.SharedKeys.v12529, maskMove103), (EN.Certificate.SharedKeys.v09835, maskMove108), (EN.Certificate.SharedKeys.v12622, maskMove104), (EN.Certificate.SharedKeys.v09585, maskMove89), (EN.Certificate.SharedKeys.v12577, maskMove90), (EN.Certificate.SharedKeys.v09965, maskMove91), (EN.Certificate.SharedKeys.v12722, maskMove92), (EN.Certificate.SharedKeys.v12791, maskMove93), (EN.Certificate.SharedKeys.v13019, maskMove94), (EN.Certificate.SharedKeys.v13100, maskMove95), (EN.Certificate.SharedKeys.v13378, maskMove96)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-68123) 67108864, #[(⟨4, 15, 0, 3, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 3, #[1, 0, 1, 0]⟩, -1), (⟨5, 31, 0, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 207, 0, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00386, maskMove63), (EN.Certificate.SharedKeys.v00929, maskMove112), (EN.Certificate.SharedKeys.v01505, maskMove78), (EN.Certificate.SharedKeys.v01588, maskMove66), (EN.Certificate.SharedKeys.v02330, maskMove68), (EN.Certificate.SharedKeys.v02462, maskMove113), (EN.Certificate.SharedKeys.v02883, maskMove76), (EN.Certificate.SharedKeys.v03006, maskMove70), (EN.Certificate.SharedKeys.v03446, maskMove72)]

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

end EN.Certificate.ReplayDegreeRows.Rows05056
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05072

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
  source := 279
  destination := 59
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 3
  source := 287
  destination := 63
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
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
  source := 791
  destination := 221
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 3
  source := 799
  destination := 223
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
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
  source := 87
  destination := 59
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 3
  source := 95
  destination := 63
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 3
  source := 599
  destination := 221
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 3
  source := 607
  destination := 223
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 3
  source := 535
  destination := 185
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 3
  source := 543
  destination := 207
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 3
  source := 59
  destination := 59
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 363
  destination := 123
  witness := ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 4
  source := 379
  destination := 247
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 2411
  destination := 695
  witness := ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 2427
  destination := 759
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 8555
  destination := 761
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 8571
  destination := 763
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 10603
  destination := 1781
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 10619
  destination := 1783
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 16747
  destination := 701
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 16763
  destination := 763
  witness := ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 18795
  destination := 1751
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 18811
  destination := 1783
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 24939
  destination := 1883
  witness := ⟨#[2, 0, 4, 5, 3, 1], #[1, 5, 0, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 24955
  destination := 1915
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 26987
  destination := 1917
  witness := ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 4
  source := 27003
  destination := 1919
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 4
  source := 16491
  destination := 694
  witness := ⟨#[2, 0, 3, 5, 1, 4], #[1, 4, 0, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 4
  source := 16507
  destination := 761
  witness := ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 4
  source := 18539
  destination := 1749
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 4
  source := 18555
  destination := 1781
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 4
  source := 24683
  destination := 1881
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 4
  source := 24699
  destination := 1883
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 4
  source := 26731
  destination := 1916
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 4
  source := 26747
  destination := 1917
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 3
  source := 59
  destination := 59
  witness := ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 4
  source := 123
  destination := 123
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 4
  source := 2171
  destination := 695
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 4
  source := 8315
  destination := 701
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 4
  source := 10363
  destination := 1751
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 4
  source := 2155
  destination := 691
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 4
  source := 10347
  destination := 1749
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 4
  source := 8299
  destination := 694
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 4
  source := 694
  destination := 694
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 2422
  destination := 2422
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 3446
  destination := 2926
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 18806
  destination := 2937
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 19830
  destination := 6894
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 133494
  destination := 6830
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 134518
  destination := 7086
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 149878
  destination := 39534
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 150902
  destination := 39662
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 526710
  destination := 6841
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 527734
  destination := 39541
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 543094
  destination := 7093
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 544118
  destination := 39667
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 657782
  destination := 43821
  witness := ⟨#[0, 5, 1, 4, 2, 6, 3], #[0, 2, 4, 6, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 658806
  destination := 43885
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 674166
  destination := 43891
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 675190
  destination := 44013
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 1050998
  destination := 41954
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 1052022
  destination := 41958
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 1067382
  destination := 42221
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 1068406
  destination := 44006
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 1182070
  destination := 44008
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1183094
  destination := 44010
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1198454
  destination := 44461
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1199478
  destination := 44463
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1575286
  destination := 44339
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1576310
  destination := 44467
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1591670
  destination := 44403
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1592694
  destination := 44471
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1706358
  destination := 44473
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1707382
  destination := 44475
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1722742
  destination := 44477
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1723766
  destination := 44479
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 3414
  destination := 2546
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 19798
  destination := 6890
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 134486
  destination := 6892
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 150870
  destination := 39658
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 527702
  destination := 39537
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 544086
  destination := 39665
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 658774
  destination := 43884
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 675158
  destination := 44012
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 1051990
  destination := 39540
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 1068374
  destination := 43878
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 1183062
  destination := 43892
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 1199446
  destination := 44462
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 1576278
  destination := 44466
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 1592662
  destination := 44470
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 1707350
  destination := 44474
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 1723734
  destination := 44478
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 18774
  destination := 2859
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 149846
  destination := 39526
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 543062
  destination := 7089
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 674134
  destination := 43889
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 5
  source := 1067350
  destination := 42101
  witness := ⟨#[1, 3, 0, 6, 4, 2, 5], #[2, 0, 5, 1, 4, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 5
  source := 1198422
  destination := 44460
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 5
  source := 1591638
  destination := 44341
  witness := ⟨#[1, 5, 0, 6, 2, 4, 3], #[2, 0, 4, 6, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 5
  source := 1722710
  destination := 44476
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 5
  source := 133462
  destination := 6821
  witness := ⟨#[1, 2, 3, 0, 4, 5, 6], #[3, 0, 1, 2, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 5
  source := 657750
  destination := 43814
  witness := ⟨#[0, 4, 3, 2, 1, 6, 5], #[0, 4, 3, 2, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 5
  source := 1182038
  destination := 43888
  witness := ⟨#[2, 0, 5, 1, 6, 3, 4], #[1, 3, 0, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 5
  source := 1706326
  destination := 44472
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 5
  source := 526678
  destination := 6826
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 5
  source := 1575254
  destination := 44337
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 5
  source := 1050966
  destination := 39524
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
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

noncomputable def maskMove114 : CheckedMaskMove where
  level := 3
  source := 351
  destination := 191
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove115 : CheckedMaskMove where
  level := 3
  source := 543
  destination := 207
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove116 : CheckedMaskMove where
  level := 3
  source := 799
  destination := 223
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-730105) 16777216, #[(⟨4, 15, 0, 3, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 3, #[0, 0, 2, 0]⟩, -1), (⟨5, 59, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 3, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00370, maskMove0), (EN.Certificate.SharedKeys.v01211, maskMove1), (EN.Certificate.SharedKeys.v01588, maskMove2), (EN.Certificate.SharedKeys.v02092, maskMove3), (EN.Certificate.SharedKeys.v02330, maskMove4), (EN.Certificate.SharedKeys.v02745, maskMove5), (EN.Certificate.SharedKeys.v03006, maskMove6), (EN.Certificate.SharedKeys.v03200, maskMove7), (EN.Certificate.SharedKeys.v03446, maskMove8)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (38159) 524288, #[(⟨4, 15, 0, 3, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 3, #[0, 1, 1, 0]⟩, -1), (⟨5, 59, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 0, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00376, maskMove0), (EN.Certificate.SharedKeys.v01126, maskMove9), (EN.Certificate.SharedKeys.v01505, maskMove10), (EN.Certificate.SharedKeys.v02092, maskMove3), (EN.Certificate.SharedKeys.v02330, maskMove4), (EN.Certificate.SharedKeys.v02587, maskMove11), (EN.Certificate.SharedKeys.v02883, maskMove12), (EN.Certificate.SharedKeys.v03200, maskMove7), (EN.Certificate.SharedKeys.v03446, maskMove8)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-2288943) 67108864, #[(⟨4, 15, 0, 3, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 3, #[0, 0, 1, 1]⟩, -1), (⟨5, 185, 4, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 207, 0, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 3, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00368, maskMove0), (EN.Certificate.SharedKeys.v01994, maskMove13), (EN.Certificate.SharedKeys.v02462, maskMove14), (EN.Certificate.SharedKeys.v02587, maskMove11), (EN.Certificate.SharedKeys.v02883, maskMove12), (EN.Certificate.SharedKeys.v02745, maskMove5), (EN.Certificate.SharedKeys.v03006, maskMove6), (EN.Certificate.SharedKeys.v03200, maskMove7), (EN.Certificate.SharedKeys.v03446, maskMove8)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-574679) 33554432, #[(⟨5, 59, 1, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 59, 1, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 123, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 3, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 759, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 761, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1915, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 6, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01212, maskMove15), (EN.Certificate.SharedKeys.v04013, maskMove16), (EN.Certificate.SharedKeys.v04293, maskMove17), (EN.Certificate.SharedKeys.v05285, maskMove18), (EN.Certificate.SharedKeys.v05926, maskMove19), (EN.Certificate.SharedKeys.v06126, maskMove20), (EN.Certificate.SharedKeys.v06537, maskMove21), (EN.Certificate.SharedKeys.v08734, maskMove22), (EN.Certificate.SharedKeys.v08989, maskMove23), (EN.Certificate.SharedKeys.v05606, maskMove24), (EN.Certificate.SharedKeys.v06539, maskMove25), (EN.Certificate.SharedKeys.v08406, maskMove26), (EN.Certificate.SharedKeys.v08990, maskMove27), (EN.Certificate.SharedKeys.v09702, maskMove28), (EN.Certificate.SharedKeys.v10272, maskMove29), (EN.Certificate.SharedKeys.v10672, maskMove30), (EN.Certificate.SharedKeys.v10906, maskMove31)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (7063) 67108864, #[(⟨5, 59, 1, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 59, 1, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 694, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 761, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1749, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1883, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1915, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 6, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01206, maskMove15), (EN.Certificate.SharedKeys.v05141, maskMove32), (EN.Certificate.SharedKeys.v06128, maskMove33), (EN.Certificate.SharedKeys.v05606, maskMove24), (EN.Certificate.SharedKeys.v06539, maskMove25), (EN.Certificate.SharedKeys.v08250, maskMove34), (EN.Certificate.SharedKeys.v08735, maskMove35), (EN.Certificate.SharedKeys.v08406, maskMove26), (EN.Certificate.SharedKeys.v08990, maskMove27), (EN.Certificate.SharedKeys.v09583, maskMove36), (EN.Certificate.SharedKeys.v09700, maskMove37), (EN.Certificate.SharedKeys.v09702, maskMove28), (EN.Certificate.SharedKeys.v10272, maskMove29), (EN.Certificate.SharedKeys.v10388, maskMove38), (EN.Certificate.SharedKeys.v10671, maskMove39), (EN.Certificate.SharedKeys.v10672, maskMove30), (EN.Certificate.SharedKeys.v10906, maskMove31)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-245247) 67108864, #[(⟨5, 59, 1, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 59, 1, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 123, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 247, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 761, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 759, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1915, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1751, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01213, maskMove40), (EN.Certificate.SharedKeys.v04012, maskMove41), (EN.Certificate.SharedKeys.v04293, maskMove17), (EN.Certificate.SharedKeys.v05284, maskMove42), (EN.Certificate.SharedKeys.v05926, maskMove19), (EN.Certificate.SharedKeys.v05603, maskMove43), (EN.Certificate.SharedKeys.v06537, maskMove21), (EN.Certificate.SharedKeys.v08405, maskMove44), (EN.Certificate.SharedKeys.v08989, maskMove23), (EN.Certificate.SharedKeys.v06128, maskMove33), (EN.Certificate.SharedKeys.v06539, maskMove25), (EN.Certificate.SharedKeys.v08735, maskMove35), (EN.Certificate.SharedKeys.v08990, maskMove27), (EN.Certificate.SharedKeys.v09700, maskMove37), (EN.Certificate.SharedKeys.v10272, maskMove29), (EN.Certificate.SharedKeys.v10671, maskMove39), (EN.Certificate.SharedKeys.v10906, maskMove31)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (1051609) 67108864, #[(⟨5, 59, 1, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 59, 1, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 691, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 759, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 6, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01209, maskMove15), (EN.Certificate.SharedKeys.v04911, maskMove45), (EN.Certificate.SharedKeys.v05284, maskMove42), (EN.Certificate.SharedKeys.v05285, maskMove18), (EN.Certificate.SharedKeys.v05926, maskMove19), (EN.Certificate.SharedKeys.v08247, maskMove46), (EN.Certificate.SharedKeys.v08405, maskMove44), (EN.Certificate.SharedKeys.v08734, maskMove22), (EN.Certificate.SharedKeys.v08989, maskMove23), (EN.Certificate.SharedKeys.v08250, maskMove34), (EN.Certificate.SharedKeys.v08735, maskMove35), (EN.Certificate.SharedKeys.v08406, maskMove26), (EN.Certificate.SharedKeys.v08990, maskMove27), (EN.Certificate.SharedKeys.v10388, maskMove38), (EN.Certificate.SharedKeys.v10671, maskMove39), (EN.Certificate.SharedKeys.v10672, maskMove30), (EN.Certificate.SharedKeys.v10906, maskMove31)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-16299) 67108864, #[(⟨5, 59, 1, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 59, 1, 4, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 694, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 761, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1883, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1915, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1749, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 6, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01207, maskMove40), (EN.Certificate.SharedKeys.v05137, maskMove47), (EN.Certificate.SharedKeys.v05603, maskMove43), (EN.Certificate.SharedKeys.v06126, maskMove20), (EN.Certificate.SharedKeys.v06537, maskMove21), (EN.Certificate.SharedKeys.v08247, maskMove46), (EN.Certificate.SharedKeys.v08405, maskMove44), (EN.Certificate.SharedKeys.v08734, maskMove22), (EN.Certificate.SharedKeys.v08989, maskMove23), (EN.Certificate.SharedKeys.v09583, maskMove36), (EN.Certificate.SharedKeys.v09700, maskMove37), (EN.Certificate.SharedKeys.v09702, maskMove28), (EN.Certificate.SharedKeys.v10272, maskMove29), (EN.Certificate.SharedKeys.v10388, maskMove38), (EN.Certificate.SharedKeys.v10671, maskMove39), (EN.Certificate.SharedKeys.v10672, maskMove30), (EN.Certificate.SharedKeys.v10906, maskMove31)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-497333) 67108864, #[(⟨6, 694, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2422, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2937, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05142, maskMove48), (EN.Certificate.SharedKeys.v16292, maskMove49), (EN.Certificate.SharedKeys.v16947, maskMove50), (EN.Certificate.SharedKeys.v17042, maskMove51), (EN.Certificate.SharedKeys.v18535, maskMove52), (EN.Certificate.SharedKeys.v18125, maskMove53), (EN.Certificate.SharedKeys.v18864, maskMove54), (EN.Certificate.SharedKeys.v21970, maskMove55), (EN.Certificate.SharedKeys.v22593, maskMove56), (EN.Certificate.SharedKeys.v18234, maskMove57), (EN.Certificate.SharedKeys.v22201, maskMove58), (EN.Certificate.SharedKeys.v19074, maskMove59), (EN.Certificate.SharedKeys.v22777, maskMove60), (EN.Certificate.SharedKeys.v25679, maskMove61), (EN.Certificate.SharedKeys.v25891, maskMove62), (EN.Certificate.SharedKeys.v26041, maskMove63), (EN.Certificate.SharedKeys.v26802, maskMove64), (EN.Certificate.SharedKeys.v24170, maskMove65), (EN.Certificate.SharedKeys.v24234, maskMove66), (EN.Certificate.SharedKeys.v24738, maskMove67), (EN.Certificate.SharedKeys.v26454, maskMove68), (EN.Certificate.SharedKeys.v26526, maskMove69), (EN.Certificate.SharedKeys.v26636, maskMove70), (EN.Certificate.SharedKeys.v28123, maskMove71), (EN.Certificate.SharedKeys.v28245, maskMove72), (EN.Certificate.SharedKeys.v27433, maskMove73), (EN.Certificate.SharedKeys.v28301, maskMove74), (EN.Certificate.SharedKeys.v27742, maskMove75), (EN.Certificate.SharedKeys.v28422, maskMove76), (EN.Certificate.SharedKeys.v28522, maskMove77), (EN.Certificate.SharedKeys.v28643, maskMove78), (EN.Certificate.SharedKeys.v28764, maskMove79), (EN.Certificate.SharedKeys.v28908, maskMove80)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-281739) 33554432, #[(⟨6, 694, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2546, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6890, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05141, maskMove48), (EN.Certificate.SharedKeys.v16433, maskMove81), (EN.Certificate.SharedKeys.v16947, maskMove50), (EN.Certificate.SharedKeys.v18399, maskMove82), (EN.Certificate.SharedKeys.v18535, maskMove52), (EN.Certificate.SharedKeys.v18455, maskMove83), (EN.Certificate.SharedKeys.v18864, maskMove54), (EN.Certificate.SharedKeys.v22536, maskMove84), (EN.Certificate.SharedKeys.v22593, maskMove56), (EN.Certificate.SharedKeys.v22060, maskMove85), (EN.Certificate.SharedKeys.v22201, maskMove58), (EN.Certificate.SharedKeys.v22688, maskMove86), (EN.Certificate.SharedKeys.v22777, maskMove60), (EN.Certificate.SharedKeys.v25846, maskMove87), (EN.Certificate.SharedKeys.v25891, maskMove62), (EN.Certificate.SharedKeys.v26736, maskMove88), (EN.Certificate.SharedKeys.v26802, maskMove64), (EN.Certificate.SharedKeys.v22179, maskMove89), (EN.Certificate.SharedKeys.v24234, maskMove66), (EN.Certificate.SharedKeys.v25775, maskMove90), (EN.Certificate.SharedKeys.v26454, maskMove68), (EN.Certificate.SharedKeys.v26089, maskMove91), (EN.Certificate.SharedKeys.v26636, maskMove70), (EN.Certificate.SharedKeys.v28179, maskMove92), (EN.Certificate.SharedKeys.v28245, maskMove72), (EN.Certificate.SharedKeys.v28270, maskMove93), (EN.Certificate.SharedKeys.v28301, maskMove74), (EN.Certificate.SharedKeys.v28356, maskMove94), (EN.Certificate.SharedKeys.v28422, maskMove76), (EN.Certificate.SharedKeys.v28577, maskMove95), (EN.Certificate.SharedKeys.v28643, maskMove78), (EN.Certificate.SharedKeys.v28830, maskMove96), (EN.Certificate.SharedKeys.v28908, maskMove80)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-159711) 33554432, #[(⟨6, 694, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2859, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2937, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6890, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05140, maskMove48), (EN.Certificate.SharedKeys.v16709, maskMove97), (EN.Certificate.SharedKeys.v17042, maskMove51), (EN.Certificate.SharedKeys.v18399, maskMove82), (EN.Certificate.SharedKeys.v18535, maskMove52), (EN.Certificate.SharedKeys.v21834, maskMove98), (EN.Certificate.SharedKeys.v21970, maskMove55), (EN.Certificate.SharedKeys.v22536, maskMove84), (EN.Certificate.SharedKeys.v22593, maskMove56), (EN.Certificate.SharedKeys.v18947, maskMove99), (EN.Certificate.SharedKeys.v19074, maskMove59), (EN.Certificate.SharedKeys.v22688, maskMove86), (EN.Certificate.SharedKeys.v22777, maskMove60), (EN.Certificate.SharedKeys.v25995, maskMove100), (EN.Certificate.SharedKeys.v26041, maskMove63), (EN.Certificate.SharedKeys.v26736, maskMove88), (EN.Certificate.SharedKeys.v26802, maskMove64), (EN.Certificate.SharedKeys.v24503, maskMove101), (EN.Certificate.SharedKeys.v24738, maskMove67), (EN.Certificate.SharedKeys.v25775, maskMove90), (EN.Certificate.SharedKeys.v26454, maskMove68), (EN.Certificate.SharedKeys.v28089, maskMove102), (EN.Certificate.SharedKeys.v28123, maskMove71), (EN.Certificate.SharedKeys.v28179, maskMove92), (EN.Certificate.SharedKeys.v28245, maskMove72), (EN.Certificate.SharedKeys.v27491, maskMove103), (EN.Certificate.SharedKeys.v27742, maskMove75), (EN.Certificate.SharedKeys.v28356, maskMove94), (EN.Certificate.SharedKeys.v28422, maskMove76), (EN.Certificate.SharedKeys.v28698, maskMove104), (EN.Certificate.SharedKeys.v28764, maskMove79), (EN.Certificate.SharedKeys.v28830, maskMove96), (EN.Certificate.SharedKeys.v28908, maskMove80)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (1219741) 67108864, #[(⟨6, 694, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6821, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05139, maskMove48), (EN.Certificate.SharedKeys.v17925, maskMove105), (EN.Certificate.SharedKeys.v18125, maskMove53), (EN.Certificate.SharedKeys.v18455, maskMove83), (EN.Certificate.SharedKeys.v18864, maskMove54), (EN.Certificate.SharedKeys.v21834, maskMove98), (EN.Certificate.SharedKeys.v21970, maskMove55), (EN.Certificate.SharedKeys.v22536, maskMove84), (EN.Certificate.SharedKeys.v22593, maskMove56), (EN.Certificate.SharedKeys.v25625, maskMove106), (EN.Certificate.SharedKeys.v25679, maskMove61), (EN.Certificate.SharedKeys.v25846, maskMove87), (EN.Certificate.SharedKeys.v25891, maskMove62), (EN.Certificate.SharedKeys.v25995, maskMove100), (EN.Certificate.SharedKeys.v26041, maskMove63), (EN.Certificate.SharedKeys.v26736, maskMove88), (EN.Certificate.SharedKeys.v26802, maskMove64), (EN.Certificate.SharedKeys.v25971, maskMove107), (EN.Certificate.SharedKeys.v26526, maskMove69), (EN.Certificate.SharedKeys.v26089, maskMove91), (EN.Certificate.SharedKeys.v26636, maskMove70), (EN.Certificate.SharedKeys.v28089, maskMove102), (EN.Certificate.SharedKeys.v28123, maskMove71), (EN.Certificate.SharedKeys.v28179, maskMove92), (EN.Certificate.SharedKeys.v28245, maskMove72), (EN.Certificate.SharedKeys.v28467, maskMove108), (EN.Certificate.SharedKeys.v28522, maskMove77), (EN.Certificate.SharedKeys.v28577, maskMove95), (EN.Certificate.SharedKeys.v28643, maskMove78), (EN.Certificate.SharedKeys.v28698, maskMove104), (EN.Certificate.SharedKeys.v28764, maskMove79), (EN.Certificate.SharedKeys.v28830, maskMove96), (EN.Certificate.SharedKeys.v28908, maskMove80)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (368827) 33554432, #[(⟨6, 694, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6826, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05138, maskMove48), (EN.Certificate.SharedKeys.v18003, maskMove109), (EN.Certificate.SharedKeys.v18234, maskMove57), (EN.Certificate.SharedKeys.v22060, maskMove85), (EN.Certificate.SharedKeys.v22201, maskMove58), (EN.Certificate.SharedKeys.v18947, maskMove99), (EN.Certificate.SharedKeys.v19074, maskMove59), (EN.Certificate.SharedKeys.v22688, maskMove86), (EN.Certificate.SharedKeys.v22777, maskMove60), (EN.Certificate.SharedKeys.v25625, maskMove106), (EN.Certificate.SharedKeys.v25679, maskMove61), (EN.Certificate.SharedKeys.v25846, maskMove87), (EN.Certificate.SharedKeys.v25891, maskMove62), (EN.Certificate.SharedKeys.v25995, maskMove100), (EN.Certificate.SharedKeys.v26041, maskMove63), (EN.Certificate.SharedKeys.v26736, maskMove88), (EN.Certificate.SharedKeys.v26802, maskMove64), (EN.Certificate.SharedKeys.v27411, maskMove110), (EN.Certificate.SharedKeys.v27433, maskMove73), (EN.Certificate.SharedKeys.v28270, maskMove93), (EN.Certificate.SharedKeys.v28301, maskMove74), (EN.Certificate.SharedKeys.v27491, maskMove103), (EN.Certificate.SharedKeys.v27742, maskMove75), (EN.Certificate.SharedKeys.v28356, maskMove94), (EN.Certificate.SharedKeys.v28422, maskMove76), (EN.Certificate.SharedKeys.v28467, maskMove108), (EN.Certificate.SharedKeys.v28522, maskMove77), (EN.Certificate.SharedKeys.v28577, maskMove95), (EN.Certificate.SharedKeys.v28643, maskMove78), (EN.Certificate.SharedKeys.v28698, maskMove104), (EN.Certificate.SharedKeys.v28764, maskMove79), (EN.Certificate.SharedKeys.v28830, maskMove96), (EN.Certificate.SharedKeys.v28908, maskMove80)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex4 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (154799) 16777216, #[(⟨6, 694, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39524, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05137, maskMove48), (EN.Certificate.SharedKeys.v21800, maskMove111), (EN.Certificate.SharedKeys.v24170, maskMove65), (EN.Certificate.SharedKeys.v22179, maskMove89), (EN.Certificate.SharedKeys.v24234, maskMove66), (EN.Certificate.SharedKeys.v24503, maskMove101), (EN.Certificate.SharedKeys.v24738, maskMove67), (EN.Certificate.SharedKeys.v25775, maskMove90), (EN.Certificate.SharedKeys.v26454, maskMove68), (EN.Certificate.SharedKeys.v25971, maskMove107), (EN.Certificate.SharedKeys.v26526, maskMove69), (EN.Certificate.SharedKeys.v26089, maskMove91), (EN.Certificate.SharedKeys.v26636, maskMove70), (EN.Certificate.SharedKeys.v28089, maskMove102), (EN.Certificate.SharedKeys.v28123, maskMove71), (EN.Certificate.SharedKeys.v28179, maskMove92), (EN.Certificate.SharedKeys.v28245, maskMove72), (EN.Certificate.SharedKeys.v27411, maskMove110), (EN.Certificate.SharedKeys.v27433, maskMove73), (EN.Certificate.SharedKeys.v28270, maskMove93), (EN.Certificate.SharedKeys.v28301, maskMove74), (EN.Certificate.SharedKeys.v27491, maskMove103), (EN.Certificate.SharedKeys.v27742, maskMove75), (EN.Certificate.SharedKeys.v28356, maskMove94), (EN.Certificate.SharedKeys.v28422, maskMove76), (EN.Certificate.SharedKeys.v28467, maskMove108), (EN.Certificate.SharedKeys.v28522, maskMove77), (EN.Certificate.SharedKeys.v28577, maskMove95), (EN.Certificate.SharedKeys.v28643, maskMove78), (EN.Certificate.SharedKeys.v28698, maskMove104), (EN.Certificate.SharedKeys.v28764, maskMove79), (EN.Certificate.SharedKeys.v28830, maskMove96), (EN.Certificate.SharedKeys.v28908, maskMove80)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex5 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 3), (0, 3), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-953471) 33554432, #[(⟨4, 15, 2, 2, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 2, 2, #[1, 0, 1, 0]⟩, -1), (⟨5, 31, 2, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 3, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 191, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 207, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00414, maskMove0), (EN.Certificate.SharedKeys.v00947, maskMove112), (EN.Certificate.SharedKeys.v01623, maskMove113), (EN.Certificate.SharedKeys.v01627, maskMove2), (EN.Certificate.SharedKeys.v02364, maskMove114), (EN.Certificate.SharedKeys.v02423, maskMove115), (EN.Certificate.SharedKeys.v02925, maskMove12), (EN.Certificate.SharedKeys.v02934, maskMove116), (EN.Certificate.SharedKeys.v03467, maskMove8)]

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
  replayPatternAt 2 ⟨15, (0, 3), (0, 3), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-3632357) 67108864, #[(⟨4, 15, 2, 2, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 2, 2, #[0, 0, 2, 0]⟩, -1), (⟨5, 59, 3, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00405, maskMove0), (EN.Certificate.SharedKeys.v01248, maskMove1), (EN.Certificate.SharedKeys.v01627, maskMove2), (EN.Certificate.SharedKeys.v02155, maskMove3), (EN.Certificate.SharedKeys.v02364, maskMove114), (EN.Certificate.SharedKeys.v02630, maskMove5), (EN.Certificate.SharedKeys.v02934, maskMove116), (EN.Certificate.SharedKeys.v03221, maskMove7), (EN.Certificate.SharedKeys.v03467, maskMove8)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05072
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05088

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
  source := 123
  destination := 123
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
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
  source := 2171
  destination := 695
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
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
  source := 8315
  destination := 701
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
  source := 10363
  destination := 1751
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
  source := 16507
  destination := 761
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
  source := 18555
  destination := 1781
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
  source := 24699
  destination := 1883
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 24955
  destination := 1915
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 26747
  destination := 1917
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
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
  source := 8299
  destination := 694
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 4
  source := 8555
  destination := 761
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 4
  source := 10347
  destination := 1749
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 4
  source := 10603
  destination := 1781
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 4
  source := 24683
  destination := 1881
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 4
  source := 24939
  destination := 1883
  witness := ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩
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
  source := 26987
  destination := 1917
  witness := ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 4
  source := 363
  destination := 123
  witness := ⟨#[1, 0, 2, 5, 3, 4], #[1, 0, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 4
  source := 2411
  destination := 695
  witness := ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 4
  source := 16747
  destination := 701
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 4
  source := 18795
  destination := 1751
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 4
  source := 2155
  destination := 691
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 4
  source := 18539
  destination := 1749
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 4
  source := 16491
  destination := 694
  witness := ⟨#[2, 0, 3, 5, 1, 4], #[1, 4, 0, 2, 5, 3]⟩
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
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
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
  level := 4
  source := 363
  destination := 123
  witness := ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 4
  source := 8555
  destination := 761
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 3
  source := 59
  destination := 59
  witness := ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 3), (0, 3), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (603045) 33554432, #[(⟨4, 15, 2, 2, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 2, 2, #[0, 1, 1, 0]⟩, -1), (⟨5, 59, 3, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 3, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00408, maskMove0), (EN.Certificate.SharedKeys.v01244, maskMove1), (EN.Certificate.SharedKeys.v01623, maskMove2), (EN.Certificate.SharedKeys.v02155, maskMove3), (EN.Certificate.SharedKeys.v02364, maskMove4), (EN.Certificate.SharedKeys.v02621, maskMove5), (EN.Certificate.SharedKeys.v02925, maskMove6), (EN.Certificate.SharedKeys.v03221, maskMove7), (EN.Certificate.SharedKeys.v03467, maskMove8)]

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
  replayPatternAt 2 ⟨15, (0, 3), (0, 3), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-298299) 33554432, #[(⟨4, 15, 2, 2, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 2, 2, #[0, 0, 1, 1]⟩, -1), (⟨5, 185, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 207, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00403, maskMove0), (EN.Certificate.SharedKeys.v01835, maskMove9), (EN.Certificate.SharedKeys.v02423, maskMove10), (EN.Certificate.SharedKeys.v02621, maskMove5), (EN.Certificate.SharedKeys.v02925, maskMove6), (EN.Certificate.SharedKeys.v02630, maskMove11), (EN.Certificate.SharedKeys.v02934, maskMove12), (EN.Certificate.SharedKeys.v03221, maskMove7), (EN.Certificate.SharedKeys.v03467, maskMove8)]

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
  replayPatternAt 3 ⟨59, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-491367) 16777216, #[(⟨5, 59, 3, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 59, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 123, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 759, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 761, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1915, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01255, maskMove13), (EN.Certificate.SharedKeys.v04026, maskMove14), (EN.Certificate.SharedKeys.v04310, maskMove15), (EN.Certificate.SharedKeys.v05341, maskMove16), (EN.Certificate.SharedKeys.v05950, maskMove17), (EN.Certificate.SharedKeys.v05620, maskMove18), (EN.Certificate.SharedKeys.v06553, maskMove19), (EN.Certificate.SharedKeys.v08420, maskMove20), (EN.Certificate.SharedKeys.v09004, maskMove21), (EN.Certificate.SharedKeys.v06163, maskMove22), (EN.Certificate.SharedKeys.v06614, maskMove23), (EN.Certificate.SharedKeys.v08867, maskMove24), (EN.Certificate.SharedKeys.v09076, maskMove25), (EN.Certificate.SharedKeys.v09669, maskMove26), (EN.Certificate.SharedKeys.v10250, maskMove27), (EN.Certificate.SharedKeys.v10686, maskMove28), (EN.Certificate.SharedKeys.v10919, maskMove29)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-5029539) 67108864, #[(⟨5, 59, 3, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 59, 3, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 694, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 761, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1749, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1915, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01243, maskMove13), (EN.Certificate.SharedKeys.v05148, maskMove30), (EN.Certificate.SharedKeys.v05620, maskMove18), (EN.Certificate.SharedKeys.v06140, maskMove31), (EN.Certificate.SharedKeys.v06553, maskMove19), (EN.Certificate.SharedKeys.v08276, maskMove32), (EN.Certificate.SharedKeys.v08420, maskMove20), (EN.Certificate.SharedKeys.v08763, maskMove33), (EN.Certificate.SharedKeys.v09004, maskMove21), (EN.Certificate.SharedKeys.v09537, maskMove34), (EN.Certificate.SharedKeys.v09669, maskMove26), (EN.Certificate.SharedKeys.v09708, maskMove35), (EN.Certificate.SharedKeys.v10250, maskMove27), (EN.Certificate.SharedKeys.v10401, maskMove36), (EN.Certificate.SharedKeys.v10686, maskMove28), (EN.Certificate.SharedKeys.v10720, maskMove37), (EN.Certificate.SharedKeys.v10919, maskMove29)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (18801) 33554432, #[(⟨5, 59, 3, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 59, 3, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 123, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 247, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 761, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 759, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1915, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01250, maskMove13), (EN.Certificate.SharedKeys.v04063, maskMove38), (EN.Certificate.SharedKeys.v04310, maskMove15), (EN.Certificate.SharedKeys.v05389, maskMove39), (EN.Certificate.SharedKeys.v05950, maskMove17), (EN.Certificate.SharedKeys.v06140, maskMove31), (EN.Certificate.SharedKeys.v06553, maskMove19), (EN.Certificate.SharedKeys.v08763, maskMove33), (EN.Certificate.SharedKeys.v09004, maskMove21), (EN.Certificate.SharedKeys.v05645, maskMove40), (EN.Certificate.SharedKeys.v06614, maskMove23), (EN.Certificate.SharedKeys.v08466, maskMove41), (EN.Certificate.SharedKeys.v09076, maskMove25), (EN.Certificate.SharedKeys.v09708, maskMove35), (EN.Certificate.SharedKeys.v10250, maskMove27), (EN.Certificate.SharedKeys.v10720, maskMove37), (EN.Certificate.SharedKeys.v10919, maskMove29)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (1996713) 67108864, #[(⟨5, 59, 3, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 59, 3, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 691, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 759, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01246, maskMove13), (EN.Certificate.SharedKeys.v04928, maskMove42), (EN.Certificate.SharedKeys.v05341, maskMove16), (EN.Certificate.SharedKeys.v05389, maskMove39), (EN.Certificate.SharedKeys.v05950, maskMove17), (EN.Certificate.SharedKeys.v08276, maskMove32), (EN.Certificate.SharedKeys.v08420, maskMove20), (EN.Certificate.SharedKeys.v08763, maskMove33), (EN.Certificate.SharedKeys.v09004, maskMove21), (EN.Certificate.SharedKeys.v08314, maskMove43), (EN.Certificate.SharedKeys.v08867, maskMove24), (EN.Certificate.SharedKeys.v08466, maskMove41), (EN.Certificate.SharedKeys.v09076, maskMove25), (EN.Certificate.SharedKeys.v10401, maskMove36), (EN.Certificate.SharedKeys.v10686, maskMove28), (EN.Certificate.SharedKeys.v10720, maskMove37), (EN.Certificate.SharedKeys.v10919, maskMove29)]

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
  replayPatternAt 3 ⟨59, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1687565) 67108864, #[(⟨5, 59, 3, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 59, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 694, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 761, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1915, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1749, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01242, maskMove13), (EN.Certificate.SharedKeys.v05172, maskMove44), (EN.Certificate.SharedKeys.v06163, maskMove22), (EN.Certificate.SharedKeys.v05645, maskMove40), (EN.Certificate.SharedKeys.v06614, maskMove23), (EN.Certificate.SharedKeys.v08314, maskMove43), (EN.Certificate.SharedKeys.v08867, maskMove24), (EN.Certificate.SharedKeys.v08466, maskMove41), (EN.Certificate.SharedKeys.v09076, maskMove25), (EN.Certificate.SharedKeys.v09537, maskMove34), (EN.Certificate.SharedKeys.v09669, maskMove26), (EN.Certificate.SharedKeys.v09708, maskMove35), (EN.Certificate.SharedKeys.v10250, maskMove27), (EN.Certificate.SharedKeys.v10401, maskMove36), (EN.Certificate.SharedKeys.v10686, maskMove28), (EN.Certificate.SharedKeys.v10720, maskMove37), (EN.Certificate.SharedKeys.v10919, maskMove29)]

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
  replayPatternAt 4 ⟨694, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-585115) 33554432, #[(⟨6, 694, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2422, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2937, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05149, maskMove45), (EN.Certificate.SharedKeys.v16293, maskMove46), (EN.Certificate.SharedKeys.v16954, maskMove47), (EN.Certificate.SharedKeys.v17045, maskMove48), (EN.Certificate.SharedKeys.v18536, maskMove49), (EN.Certificate.SharedKeys.v18140, maskMove50), (EN.Certificate.SharedKeys.v18873, maskMove51), (EN.Certificate.SharedKeys.v21973, maskMove52), (EN.Certificate.SharedKeys.v22594, maskMove53), (EN.Certificate.SharedKeys.v18237, maskMove54), (EN.Certificate.SharedKeys.v22205, maskMove55), (EN.Certificate.SharedKeys.v19077, maskMove56), (EN.Certificate.SharedKeys.v22781, maskMove57), (EN.Certificate.SharedKeys.v25682, maskMove58), (EN.Certificate.SharedKeys.v25892, maskMove59), (EN.Certificate.SharedKeys.v26043, maskMove60), (EN.Certificate.SharedKeys.v26803, maskMove61), (EN.Certificate.SharedKeys.v24164, maskMove62), (EN.Certificate.SharedKeys.v24231, maskMove63), (EN.Certificate.SharedKeys.v24728, maskMove64), (EN.Certificate.SharedKeys.v26450, maskMove65), (EN.Certificate.SharedKeys.v26532, maskMove66), (EN.Certificate.SharedKeys.v26642, maskMove67), (EN.Certificate.SharedKeys.v28124, maskMove68), (EN.Certificate.SharedKeys.v28246, maskMove69), (EN.Certificate.SharedKeys.v27428, maskMove70), (EN.Certificate.SharedKeys.v28303, maskMove71), (EN.Certificate.SharedKeys.v27736, maskMove72), (EN.Certificate.SharedKeys.v28423, maskMove73), (EN.Certificate.SharedKeys.v28523, maskMove74), (EN.Certificate.SharedKeys.v28644, maskMove75), (EN.Certificate.SharedKeys.v28765, maskMove76), (EN.Certificate.SharedKeys.v28909, maskMove77)]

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
  replayPatternAt 4 ⟨694, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-4148891) 67108864, #[(⟨6, 694, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2546, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6890, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05148, maskMove45), (EN.Certificate.SharedKeys.v16434, maskMove78), (EN.Certificate.SharedKeys.v16954, maskMove47), (EN.Certificate.SharedKeys.v18400, maskMove79), (EN.Certificate.SharedKeys.v18536, maskMove49), (EN.Certificate.SharedKeys.v18461, maskMove80), (EN.Certificate.SharedKeys.v18873, maskMove51), (EN.Certificate.SharedKeys.v22538, maskMove81), (EN.Certificate.SharedKeys.v22594, maskMove53), (EN.Certificate.SharedKeys.v22063, maskMove82), (EN.Certificate.SharedKeys.v22205, maskMove55), (EN.Certificate.SharedKeys.v22691, maskMove83), (EN.Certificate.SharedKeys.v22781, maskMove57), (EN.Certificate.SharedKeys.v25847, maskMove84), (EN.Certificate.SharedKeys.v25892, maskMove59), (EN.Certificate.SharedKeys.v26737, maskMove85), (EN.Certificate.SharedKeys.v26803, maskMove61), (EN.Certificate.SharedKeys.v22166, maskMove86), (EN.Certificate.SharedKeys.v24231, maskMove63), (EN.Certificate.SharedKeys.v25768, maskMove87), (EN.Certificate.SharedKeys.v26450, maskMove65), (EN.Certificate.SharedKeys.v26091, maskMove88), (EN.Certificate.SharedKeys.v26642, maskMove67), (EN.Certificate.SharedKeys.v28180, maskMove89), (EN.Certificate.SharedKeys.v28246, maskMove69), (EN.Certificate.SharedKeys.v28272, maskMove90), (EN.Certificate.SharedKeys.v28303, maskMove71), (EN.Certificate.SharedKeys.v28357, maskMove91), (EN.Certificate.SharedKeys.v28423, maskMove73), (EN.Certificate.SharedKeys.v28578, maskMove92), (EN.Certificate.SharedKeys.v28644, maskMove75), (EN.Certificate.SharedKeys.v28831, maskMove93), (EN.Certificate.SharedKeys.v28909, maskMove77)]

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
  replayPatternAt 4 ⟨694, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-362785) 16777216, #[(⟨6, 694, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2859, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2937, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6890, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05147, maskMove45), (EN.Certificate.SharedKeys.v16719, maskMove94), (EN.Certificate.SharedKeys.v17045, maskMove48), (EN.Certificate.SharedKeys.v18400, maskMove79), (EN.Certificate.SharedKeys.v18536, maskMove49), (EN.Certificate.SharedKeys.v21837, maskMove95), (EN.Certificate.SharedKeys.v21973, maskMove52), (EN.Certificate.SharedKeys.v22538, maskMove81), (EN.Certificate.SharedKeys.v22594, maskMove53), (EN.Certificate.SharedKeys.v18949, maskMove96), (EN.Certificate.SharedKeys.v19077, maskMove56), (EN.Certificate.SharedKeys.v22691, maskMove83), (EN.Certificate.SharedKeys.v22781, maskMove57), (EN.Certificate.SharedKeys.v25999, maskMove97), (EN.Certificate.SharedKeys.v26043, maskMove60), (EN.Certificate.SharedKeys.v26737, maskMove85), (EN.Certificate.SharedKeys.v26803, maskMove61), (EN.Certificate.SharedKeys.v24506, maskMove98), (EN.Certificate.SharedKeys.v24728, maskMove64), (EN.Certificate.SharedKeys.v25768, maskMove87), (EN.Certificate.SharedKeys.v26450, maskMove65), (EN.Certificate.SharedKeys.v28090, maskMove99), (EN.Certificate.SharedKeys.v28124, maskMove68), (EN.Certificate.SharedKeys.v28180, maskMove89), (EN.Certificate.SharedKeys.v28246, maskMove69), (EN.Certificate.SharedKeys.v27495, maskMove100), (EN.Certificate.SharedKeys.v27736, maskMove72), (EN.Certificate.SharedKeys.v28357, maskMove91), (EN.Certificate.SharedKeys.v28423, maskMove73), (EN.Certificate.SharedKeys.v28699, maskMove101), (EN.Certificate.SharedKeys.v28765, maskMove76), (EN.Certificate.SharedKeys.v28831, maskMove93), (EN.Certificate.SharedKeys.v28909, maskMove77)]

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
  replayPatternAt 4 ⟨694, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (250361) 8388608, #[(⟨6, 694, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6821, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05146, maskMove45), (EN.Certificate.SharedKeys.v17935, maskMove102), (EN.Certificate.SharedKeys.v18140, maskMove50), (EN.Certificate.SharedKeys.v18461, maskMove80), (EN.Certificate.SharedKeys.v18873, maskMove51), (EN.Certificate.SharedKeys.v21837, maskMove95), (EN.Certificate.SharedKeys.v21973, maskMove52), (EN.Certificate.SharedKeys.v22538, maskMove81), (EN.Certificate.SharedKeys.v22594, maskMove53), (EN.Certificate.SharedKeys.v25628, maskMove103), (EN.Certificate.SharedKeys.v25682, maskMove58), (EN.Certificate.SharedKeys.v25847, maskMove84), (EN.Certificate.SharedKeys.v25892, maskMove59), (EN.Certificate.SharedKeys.v25999, maskMove97), (EN.Certificate.SharedKeys.v26043, maskMove60), (EN.Certificate.SharedKeys.v26737, maskMove85), (EN.Certificate.SharedKeys.v26803, maskMove61), (EN.Certificate.SharedKeys.v25973, maskMove104), (EN.Certificate.SharedKeys.v26532, maskMove66), (EN.Certificate.SharedKeys.v26091, maskMove88), (EN.Certificate.SharedKeys.v26642, maskMove67), (EN.Certificate.SharedKeys.v28090, maskMove99), (EN.Certificate.SharedKeys.v28124, maskMove68), (EN.Certificate.SharedKeys.v28180, maskMove89), (EN.Certificate.SharedKeys.v28246, maskMove69), (EN.Certificate.SharedKeys.v28468, maskMove105), (EN.Certificate.SharedKeys.v28523, maskMove74), (EN.Certificate.SharedKeys.v28578, maskMove92), (EN.Certificate.SharedKeys.v28644, maskMove75), (EN.Certificate.SharedKeys.v28699, maskMove101), (EN.Certificate.SharedKeys.v28765, maskMove76), (EN.Certificate.SharedKeys.v28831, maskMove93), (EN.Certificate.SharedKeys.v28909, maskMove77)]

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
  replayPatternAt 4 ⟨694, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-1159943) 33554432, #[(⟨6, 694, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6826, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05145, maskMove45), (EN.Certificate.SharedKeys.v18004, maskMove106), (EN.Certificate.SharedKeys.v18237, maskMove54), (EN.Certificate.SharedKeys.v22063, maskMove82), (EN.Certificate.SharedKeys.v22205, maskMove55), (EN.Certificate.SharedKeys.v18949, maskMove96), (EN.Certificate.SharedKeys.v19077, maskMove56), (EN.Certificate.SharedKeys.v22691, maskMove83), (EN.Certificate.SharedKeys.v22781, maskMove57), (EN.Certificate.SharedKeys.v25628, maskMove103), (EN.Certificate.SharedKeys.v25682, maskMove58), (EN.Certificate.SharedKeys.v25847, maskMove84), (EN.Certificate.SharedKeys.v25892, maskMove59), (EN.Certificate.SharedKeys.v25999, maskMove97), (EN.Certificate.SharedKeys.v26043, maskMove60), (EN.Certificate.SharedKeys.v26737, maskMove85), (EN.Certificate.SharedKeys.v26803, maskMove61), (EN.Certificate.SharedKeys.v27403, maskMove107), (EN.Certificate.SharedKeys.v27428, maskMove70), (EN.Certificate.SharedKeys.v28272, maskMove90), (EN.Certificate.SharedKeys.v28303, maskMove71), (EN.Certificate.SharedKeys.v27495, maskMove100), (EN.Certificate.SharedKeys.v27736, maskMove72), (EN.Certificate.SharedKeys.v28357, maskMove91), (EN.Certificate.SharedKeys.v28423, maskMove73), (EN.Certificate.SharedKeys.v28468, maskMove105), (EN.Certificate.SharedKeys.v28523, maskMove74), (EN.Certificate.SharedKeys.v28578, maskMove92), (EN.Certificate.SharedKeys.v28644, maskMove75), (EN.Certificate.SharedKeys.v28699, maskMove101), (EN.Certificate.SharedKeys.v28765, maskMove76), (EN.Certificate.SharedKeys.v28831, maskMove93), (EN.Certificate.SharedKeys.v28909, maskMove77)]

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
  replayPatternAt 4 ⟨694, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-784523) 67108864, #[(⟨6, 694, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39524, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05144, maskMove45), (EN.Certificate.SharedKeys.v21785, maskMove108), (EN.Certificate.SharedKeys.v24164, maskMove62), (EN.Certificate.SharedKeys.v22166, maskMove86), (EN.Certificate.SharedKeys.v24231, maskMove63), (EN.Certificate.SharedKeys.v24506, maskMove98), (EN.Certificate.SharedKeys.v24728, maskMove64), (EN.Certificate.SharedKeys.v25768, maskMove87), (EN.Certificate.SharedKeys.v26450, maskMove65), (EN.Certificate.SharedKeys.v25973, maskMove104), (EN.Certificate.SharedKeys.v26532, maskMove66), (EN.Certificate.SharedKeys.v26091, maskMove88), (EN.Certificate.SharedKeys.v26642, maskMove67), (EN.Certificate.SharedKeys.v28090, maskMove99), (EN.Certificate.SharedKeys.v28124, maskMove68), (EN.Certificate.SharedKeys.v28180, maskMove89), (EN.Certificate.SharedKeys.v28246, maskMove69), (EN.Certificate.SharedKeys.v27403, maskMove107), (EN.Certificate.SharedKeys.v27428, maskMove70), (EN.Certificate.SharedKeys.v28272, maskMove90), (EN.Certificate.SharedKeys.v28303, maskMove71), (EN.Certificate.SharedKeys.v27495, maskMove100), (EN.Certificate.SharedKeys.v27736, maskMove72), (EN.Certificate.SharedKeys.v28357, maskMove91), (EN.Certificate.SharedKeys.v28423, maskMove73), (EN.Certificate.SharedKeys.v28468, maskMove105), (EN.Certificate.SharedKeys.v28523, maskMove74), (EN.Certificate.SharedKeys.v28578, maskMove92), (EN.Certificate.SharedKeys.v28644, maskMove75), (EN.Certificate.SharedKeys.v28699, maskMove101), (EN.Certificate.SharedKeys.v28765, maskMove76), (EN.Certificate.SharedKeys.v28831, maskMove93), (EN.Certificate.SharedKeys.v28909, maskMove77)]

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
  replayPatternAt 3 ⟨59, (0, 4), (1, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-5642005) 67108864, #[(⟨5, 59, 3, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 59, 3, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 123, 3, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 759, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 761, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 3, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1915, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 8, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01267, maskMove13), (EN.Certificate.SharedKeys.v04046, maskMove109), (EN.Certificate.SharedKeys.v04315, maskMove15), (EN.Certificate.SharedKeys.v05355, maskMove39), (EN.Certificate.SharedKeys.v05955, maskMove17), (EN.Certificate.SharedKeys.v06144, maskMove110), (EN.Certificate.SharedKeys.v06565, maskMove19), (EN.Certificate.SharedKeys.v08783, maskMove33), (EN.Certificate.SharedKeys.v09022, maskMove21), (EN.Certificate.SharedKeys.v05627, maskMove40), (EN.Certificate.SharedKeys.v06567, maskMove23), (EN.Certificate.SharedKeys.v08433, maskMove41), (EN.Certificate.SharedKeys.v09023, maskMove25), (EN.Certificate.SharedKeys.v09681, maskMove35), (EN.Certificate.SharedKeys.v10261, maskMove27), (EN.Certificate.SharedKeys.v10700, maskMove37), (EN.Certificate.SharedKeys.v10925, maskMove29)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 4), (1, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-7561073) 67108864, #[(⟨5, 59, 3, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 59, 3, 5, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 694, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 761, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1749, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1883, 3, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1915, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 8, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01261, maskMove13), (EN.Certificate.SharedKeys.v05155, maskMove44), (EN.Certificate.SharedKeys.v06147, maskMove22), (EN.Certificate.SharedKeys.v05627, maskMove40), (EN.Certificate.SharedKeys.v06567, maskMove23), (EN.Certificate.SharedKeys.v08286, maskMove43), (EN.Certificate.SharedKeys.v08784, maskMove24), (EN.Certificate.SharedKeys.v08433, maskMove41), (EN.Certificate.SharedKeys.v09023, maskMove25), (EN.Certificate.SharedKeys.v09550, maskMove34), (EN.Certificate.SharedKeys.v09680, maskMove26), (EN.Certificate.SharedKeys.v09681, maskMove35), (EN.Certificate.SharedKeys.v10261, maskMove27), (EN.Certificate.SharedKeys.v10407, maskMove36), (EN.Certificate.SharedKeys.v10699, maskMove28), (EN.Certificate.SharedKeys.v10700, maskMove37), (EN.Certificate.SharedKeys.v10925, maskMove29)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 4), (1, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-763965) 16777216, #[(⟨5, 59, 3, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 59, 3, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 123, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 247, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 761, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 759, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1915, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01268, maskMove111), (EN.Certificate.SharedKeys.v04045, maskMove14), (EN.Certificate.SharedKeys.v04315, maskMove15), (EN.Certificate.SharedKeys.v05354, maskMove16), (EN.Certificate.SharedKeys.v05955, maskMove17), (EN.Certificate.SharedKeys.v05624, maskMove18), (EN.Certificate.SharedKeys.v06565, maskMove19), (EN.Certificate.SharedKeys.v08432, maskMove20), (EN.Certificate.SharedKeys.v09022, maskMove21), (EN.Certificate.SharedKeys.v06147, maskMove22), (EN.Certificate.SharedKeys.v06567, maskMove23), (EN.Certificate.SharedKeys.v08784, maskMove24), (EN.Certificate.SharedKeys.v09023, maskMove25), (EN.Certificate.SharedKeys.v09680, maskMove26), (EN.Certificate.SharedKeys.v10261, maskMove27), (EN.Certificate.SharedKeys.v10699, maskMove28), (EN.Certificate.SharedKeys.v10925, maskMove29)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05088
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05104

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 3
  source := 59
  destination := 59
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 4
  source := 2155
  destination := 691
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 2171
  destination := 695
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 4
  source := 2411
  destination := 695
  witness := ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 4
  source := 2427
  destination := 759
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 4
  source := 10347
  destination := 1749
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 10363
  destination := 1751
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 4
  source := 10603
  destination := 1781
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 4
  source := 10619
  destination := 1783
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 4
  source := 18539
  destination := 1749
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 18555
  destination := 1781
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 18795
  destination := 1751
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 18811
  destination := 1783
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 4
  source := 26731
  destination := 1916
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 26747
  destination := 1917
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 4
  source := 26987
  destination := 1917
  witness := ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 27003
  destination := 1919
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 3
  source := 59
  destination := 59
  witness := ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 8299
  destination := 694
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 8315
  destination := 701
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 8555
  destination := 761
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 8571
  destination := 763
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 24683
  destination := 1881
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 24699
  destination := 1883
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 24939
  destination := 1883
  witness := ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 24955
  destination := 1915
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 694
  destination := 694
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 2422
  destination := 2422
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 3446
  destination := 2926
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 18806
  destination := 2937
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 19830
  destination := 6894
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 133494
  destination := 6830
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 134518
  destination := 7086
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 149878
  destination := 39534
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 150902
  destination := 39662
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 526710
  destination := 6841
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 527734
  destination := 39541
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 543094
  destination := 7093
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 544118
  destination := 39667
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 657782
  destination := 43821
  witness := ⟨#[0, 5, 1, 4, 2, 6, 3], #[0, 2, 4, 6, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 658806
  destination := 43885
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 674166
  destination := 43891
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 675190
  destination := 44013
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1050998
  destination := 41954
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1052022
  destination := 41958
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1067382
  destination := 42221
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1068406
  destination := 44006
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1182070
  destination := 44008
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1183094
  destination := 44010
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1198454
  destination := 44461
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1199478
  destination := 44463
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1575286
  destination := 44339
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1576310
  destination := 44467
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1591670
  destination := 44403
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1592694
  destination := 44471
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1706358
  destination := 44473
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1707382
  destination := 44475
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1722742
  destination := 44477
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1723766
  destination := 44479
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 3414
  destination := 2546
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 19798
  destination := 6890
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 134486
  destination := 6892
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 150870
  destination := 39658
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 527702
  destination := 39537
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 544086
  destination := 39665
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 658774
  destination := 43884
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 675158
  destination := 44012
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 1051990
  destination := 39540
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 1068374
  destination := 43878
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 1183062
  destination := 43892
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1199446
  destination := 44462
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1576278
  destination := 44466
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1592662
  destination := 44470
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1707350
  destination := 44474
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1723734
  destination := 44478
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 18774
  destination := 2859
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 149846
  destination := 39526
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 543062
  destination := 7089
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 674134
  destination := 43889
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1067350
  destination := 42101
  witness := ⟨#[1, 3, 0, 6, 4, 2, 5], #[2, 0, 5, 1, 4, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1198422
  destination := 44460
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 1591638
  destination := 44341
  witness := ⟨#[1, 5, 0, 6, 2, 4, 3], #[2, 0, 4, 6, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 1722710
  destination := 44476
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 133462
  destination := 6821
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 657750
  destination := 43814
  witness := ⟨#[0, 5, 2, 3, 1, 6, 4], #[0, 4, 2, 3, 6, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1182038
  destination := 43888
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 1706326
  destination := 44472
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 526678
  destination := 6826
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1575254
  destination := 44337
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 1050966
  destination := 39524
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 19798
  destination := 6890
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 150870
  destination := 39658
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 657750
  destination := 43814
  witness := ⟨#[0, 4, 3, 2, 1, 6, 5], #[0, 4, 3, 2, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 1050966
  destination := 39524
  witness := ⟨#[3, 1, 2, 4, 5, 0, 6], #[5, 1, 2, 0, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 3
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 3
  source := 95
  destination := 63
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 3
  source := 287
  destination := 63
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 3
  source := 351
  destination := 191
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 3
  source := 543
  destination := 207
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 3
  source := 607
  destination := 223
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 3
  source := 799
  destination := 223
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 3
  source := 863
  destination := 255
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 3
  source := 279
  destination := 59
  witness := ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 3
  source := 343
  destination := 187
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 3
  source := 791
  destination := 221
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 3
  source := 855
  destination := 254
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 4), (1, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-5350017) 67108864, #[(⟨5, 59, 3, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 59, 3, 5, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 691, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 695, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 759, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 8, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01264, maskMove0), (EN.Certificate.SharedKeys.v04932, maskMove1), (EN.Certificate.SharedKeys.v05354, maskMove2), (EN.Certificate.SharedKeys.v05355, maskMove3), (EN.Certificate.SharedKeys.v05955, maskMove4), (EN.Certificate.SharedKeys.v08285, maskMove5), (EN.Certificate.SharedKeys.v08432, maskMove6), (EN.Certificate.SharedKeys.v08783, maskMove7), (EN.Certificate.SharedKeys.v09022, maskMove8), (EN.Certificate.SharedKeys.v08286, maskMove9), (EN.Certificate.SharedKeys.v08784, maskMove10), (EN.Certificate.SharedKeys.v08433, maskMove11), (EN.Certificate.SharedKeys.v09023, maskMove12), (EN.Certificate.SharedKeys.v10407, maskMove13), (EN.Certificate.SharedKeys.v10699, maskMove14), (EN.Certificate.SharedKeys.v10700, maskMove15), (EN.Certificate.SharedKeys.v10925, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 4), (1, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-919831) 33554432, #[(⟨5, 59, 3, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 59, 3, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 694, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 761, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1883, 3, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1915, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 8, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01262, maskMove17), (EN.Certificate.SharedKeys.v05151, maskMove18), (EN.Certificate.SharedKeys.v05624, maskMove19), (EN.Certificate.SharedKeys.v06144, maskMove20), (EN.Certificate.SharedKeys.v06565, maskMove21), (EN.Certificate.SharedKeys.v08285, maskMove5), (EN.Certificate.SharedKeys.v08432, maskMove6), (EN.Certificate.SharedKeys.v08783, maskMove7), (EN.Certificate.SharedKeys.v09022, maskMove8), (EN.Certificate.SharedKeys.v09550, maskMove22), (EN.Certificate.SharedKeys.v09680, maskMove23), (EN.Certificate.SharedKeys.v09681, maskMove24), (EN.Certificate.SharedKeys.v10261, maskMove25), (EN.Certificate.SharedKeys.v10407, maskMove13), (EN.Certificate.SharedKeys.v10699, maskMove14), (EN.Certificate.SharedKeys.v10700, maskMove15), (EN.Certificate.SharedKeys.v10925, maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-4626053) 67108864, #[(⟨6, 694, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2422, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2937, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05156, maskMove26), (EN.Certificate.SharedKeys.v16295, maskMove27), (EN.Certificate.SharedKeys.v16955, maskMove28), (EN.Certificate.SharedKeys.v17046, maskMove29), (EN.Certificate.SharedKeys.v18537, maskMove30), (EN.Certificate.SharedKeys.v18141, maskMove31), (EN.Certificate.SharedKeys.v18874, maskMove32), (EN.Certificate.SharedKeys.v21974, maskMove33), (EN.Certificate.SharedKeys.v22595, maskMove34), (EN.Certificate.SharedKeys.v18238, maskMove35), (EN.Certificate.SharedKeys.v22206, maskMove36), (EN.Certificate.SharedKeys.v19079, maskMove37), (EN.Certificate.SharedKeys.v22783, maskMove38), (EN.Certificate.SharedKeys.v25684, maskMove39), (EN.Certificate.SharedKeys.v25896, maskMove40), (EN.Certificate.SharedKeys.v26045, maskMove41), (EN.Certificate.SharedKeys.v26808, maskMove42), (EN.Certificate.SharedKeys.v24149, maskMove43), (EN.Certificate.SharedKeys.v24217, maskMove44), (EN.Certificate.SharedKeys.v24730, maskMove45), (EN.Certificate.SharedKeys.v26433, maskMove46), (EN.Certificate.SharedKeys.v26502, maskMove47), (EN.Certificate.SharedKeys.v26612, maskMove48), (EN.Certificate.SharedKeys.v28126, maskMove49), (EN.Certificate.SharedKeys.v28247, maskMove50), (EN.Certificate.SharedKeys.v27430, maskMove51), (EN.Certificate.SharedKeys.v28305, maskMove52), (EN.Certificate.SharedKeys.v27739, maskMove53), (EN.Certificate.SharedKeys.v28424, maskMove54), (EN.Certificate.SharedKeys.v28524, maskMove55), (EN.Certificate.SharedKeys.v28645, maskMove56), (EN.Certificate.SharedKeys.v28766, maskMove57), (EN.Certificate.SharedKeys.v28910, maskMove58)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-4634031) 67108864, #[(⟨6, 694, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2546, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6890, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05155, maskMove26), (EN.Certificate.SharedKeys.v16419, maskMove59), (EN.Certificate.SharedKeys.v16955, maskMove28), (EN.Certificate.SharedKeys.v18391, maskMove60), (EN.Certificate.SharedKeys.v18537, maskMove30), (EN.Certificate.SharedKeys.v18436, maskMove61), (EN.Certificate.SharedKeys.v18874, maskMove32), (EN.Certificate.SharedKeys.v22527, maskMove62), (EN.Certificate.SharedKeys.v22595, maskMove34), (EN.Certificate.SharedKeys.v22064, maskMove63), (EN.Certificate.SharedKeys.v22206, maskMove36), (EN.Certificate.SharedKeys.v22692, maskMove64), (EN.Certificate.SharedKeys.v22783, maskMove38), (EN.Certificate.SharedKeys.v25849, maskMove65), (EN.Certificate.SharedKeys.v25896, maskMove40), (EN.Certificate.SharedKeys.v26742, maskMove66), (EN.Certificate.SharedKeys.v26808, maskMove42), (EN.Certificate.SharedKeys.v22148, maskMove67), (EN.Certificate.SharedKeys.v24217, maskMove44), (EN.Certificate.SharedKeys.v25742, maskMove68), (EN.Certificate.SharedKeys.v26433, maskMove46), (EN.Certificate.SharedKeys.v26073, maskMove69), (EN.Certificate.SharedKeys.v26612, maskMove48), (EN.Certificate.SharedKeys.v28181, maskMove70), (EN.Certificate.SharedKeys.v28247, maskMove50), (EN.Certificate.SharedKeys.v28274, maskMove71), (EN.Certificate.SharedKeys.v28305, maskMove52), (EN.Certificate.SharedKeys.v28358, maskMove72), (EN.Certificate.SharedKeys.v28424, maskMove54), (EN.Certificate.SharedKeys.v28579, maskMove73), (EN.Certificate.SharedKeys.v28645, maskMove56), (EN.Certificate.SharedKeys.v28832, maskMove74), (EN.Certificate.SharedKeys.v28910, maskMove58)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (477873) 16777216, #[(⟨6, 694, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2859, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2937, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6890, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05154, maskMove26), (EN.Certificate.SharedKeys.v16705, maskMove75), (EN.Certificate.SharedKeys.v17046, maskMove29), (EN.Certificate.SharedKeys.v18391, maskMove60), (EN.Certificate.SharedKeys.v18537, maskMove30), (EN.Certificate.SharedKeys.v21838, maskMove76), (EN.Certificate.SharedKeys.v21974, maskMove33), (EN.Certificate.SharedKeys.v22527, maskMove62), (EN.Certificate.SharedKeys.v22595, maskMove34), (EN.Certificate.SharedKeys.v18950, maskMove77), (EN.Certificate.SharedKeys.v19079, maskMove37), (EN.Certificate.SharedKeys.v22692, maskMove64), (EN.Certificate.SharedKeys.v22783, maskMove38), (EN.Certificate.SharedKeys.v26001, maskMove78), (EN.Certificate.SharedKeys.v26045, maskMove41), (EN.Certificate.SharedKeys.v26742, maskMove66), (EN.Certificate.SharedKeys.v26808, maskMove42), (EN.Certificate.SharedKeys.v24491, maskMove79), (EN.Certificate.SharedKeys.v24730, maskMove45), (EN.Certificate.SharedKeys.v25742, maskMove68), (EN.Certificate.SharedKeys.v26433, maskMove46), (EN.Certificate.SharedKeys.v28092, maskMove80), (EN.Certificate.SharedKeys.v28126, maskMove49), (EN.Certificate.SharedKeys.v28181, maskMove70), (EN.Certificate.SharedKeys.v28247, maskMove50), (EN.Certificate.SharedKeys.v27484, maskMove81), (EN.Certificate.SharedKeys.v27739, maskMove53), (EN.Certificate.SharedKeys.v28358, maskMove72), (EN.Certificate.SharedKeys.v28424, maskMove54), (EN.Certificate.SharedKeys.v28700, maskMove82), (EN.Certificate.SharedKeys.v28766, maskMove57), (EN.Certificate.SharedKeys.v28832, maskMove74), (EN.Certificate.SharedKeys.v28910, maskMove58)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (1931821) 67108864, #[(⟨6, 694, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 4, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6821, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05153, maskMove26), (EN.Certificate.SharedKeys.v17937, maskMove83), (EN.Certificate.SharedKeys.v18141, maskMove31), (EN.Certificate.SharedKeys.v18436, maskMove61), (EN.Certificate.SharedKeys.v18874, maskMove32), (EN.Certificate.SharedKeys.v21838, maskMove76), (EN.Certificate.SharedKeys.v21974, maskMove33), (EN.Certificate.SharedKeys.v22527, maskMove62), (EN.Certificate.SharedKeys.v22595, maskMove34), (EN.Certificate.SharedKeys.v25631, maskMove84), (EN.Certificate.SharedKeys.v25684, maskMove39), (EN.Certificate.SharedKeys.v25849, maskMove65), (EN.Certificate.SharedKeys.v25896, maskMove40), (EN.Certificate.SharedKeys.v26001, maskMove78), (EN.Certificate.SharedKeys.v26045, maskMove41), (EN.Certificate.SharedKeys.v26742, maskMove66), (EN.Certificate.SharedKeys.v26808, maskMove42), (EN.Certificate.SharedKeys.v25961, maskMove85), (EN.Certificate.SharedKeys.v26502, maskMove47), (EN.Certificate.SharedKeys.v26073, maskMove69), (EN.Certificate.SharedKeys.v26612, maskMove48), (EN.Certificate.SharedKeys.v28092, maskMove80), (EN.Certificate.SharedKeys.v28126, maskMove49), (EN.Certificate.SharedKeys.v28181, maskMove70), (EN.Certificate.SharedKeys.v28247, maskMove50), (EN.Certificate.SharedKeys.v28469, maskMove86), (EN.Certificate.SharedKeys.v28524, maskMove55), (EN.Certificate.SharedKeys.v28579, maskMove73), (EN.Certificate.SharedKeys.v28645, maskMove56), (EN.Certificate.SharedKeys.v28700, maskMove82), (EN.Certificate.SharedKeys.v28766, maskMove57), (EN.Certificate.SharedKeys.v28832, maskMove74), (EN.Certificate.SharedKeys.v28910, maskMove58)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex3 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-192813) 67108864, #[(⟨6, 694, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6826, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05152, maskMove26), (EN.Certificate.SharedKeys.v18007, maskMove87), (EN.Certificate.SharedKeys.v18238, maskMove35), (EN.Certificate.SharedKeys.v22064, maskMove63), (EN.Certificate.SharedKeys.v22206, maskMove36), (EN.Certificate.SharedKeys.v18950, maskMove77), (EN.Certificate.SharedKeys.v19079, maskMove37), (EN.Certificate.SharedKeys.v22692, maskMove64), (EN.Certificate.SharedKeys.v22783, maskMove38), (EN.Certificate.SharedKeys.v25631, maskMove84), (EN.Certificate.SharedKeys.v25684, maskMove39), (EN.Certificate.SharedKeys.v25849, maskMove65), (EN.Certificate.SharedKeys.v25896, maskMove40), (EN.Certificate.SharedKeys.v26001, maskMove78), (EN.Certificate.SharedKeys.v26045, maskMove41), (EN.Certificate.SharedKeys.v26742, maskMove66), (EN.Certificate.SharedKeys.v26808, maskMove42), (EN.Certificate.SharedKeys.v27405, maskMove88), (EN.Certificate.SharedKeys.v27430, maskMove51), (EN.Certificate.SharedKeys.v28274, maskMove71), (EN.Certificate.SharedKeys.v28305, maskMove52), (EN.Certificate.SharedKeys.v27484, maskMove81), (EN.Certificate.SharedKeys.v27739, maskMove53), (EN.Certificate.SharedKeys.v28358, maskMove72), (EN.Certificate.SharedKeys.v28424, maskMove54), (EN.Certificate.SharedKeys.v28469, maskMove86), (EN.Certificate.SharedKeys.v28524, maskMove55), (EN.Certificate.SharedKeys.v28579, maskMove73), (EN.Certificate.SharedKeys.v28645, maskMove56), (EN.Certificate.SharedKeys.v28700, maskMove82), (EN.Certificate.SharedKeys.v28766, maskMove57), (EN.Certificate.SharedKeys.v28832, maskMove74), (EN.Certificate.SharedKeys.v28910, maskMove58)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex4 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-642479) 67108864, #[(⟨6, 694, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39524, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05151, maskMove26), (EN.Certificate.SharedKeys.v21787, maskMove89), (EN.Certificate.SharedKeys.v24149, maskMove43), (EN.Certificate.SharedKeys.v22148, maskMove67), (EN.Certificate.SharedKeys.v24217, maskMove44), (EN.Certificate.SharedKeys.v24491, maskMove79), (EN.Certificate.SharedKeys.v24730, maskMove45), (EN.Certificate.SharedKeys.v25742, maskMove68), (EN.Certificate.SharedKeys.v26433, maskMove46), (EN.Certificate.SharedKeys.v25961, maskMove85), (EN.Certificate.SharedKeys.v26502, maskMove47), (EN.Certificate.SharedKeys.v26073, maskMove69), (EN.Certificate.SharedKeys.v26612, maskMove48), (EN.Certificate.SharedKeys.v28092, maskMove80), (EN.Certificate.SharedKeys.v28126, maskMove49), (EN.Certificate.SharedKeys.v28181, maskMove70), (EN.Certificate.SharedKeys.v28247, maskMove50), (EN.Certificate.SharedKeys.v27405, maskMove88), (EN.Certificate.SharedKeys.v27430, maskMove51), (EN.Certificate.SharedKeys.v28274, maskMove71), (EN.Certificate.SharedKeys.v28305, maskMove52), (EN.Certificate.SharedKeys.v27484, maskMove81), (EN.Certificate.SharedKeys.v27739, maskMove53), (EN.Certificate.SharedKeys.v28358, maskMove72), (EN.Certificate.SharedKeys.v28424, maskMove54), (EN.Certificate.SharedKeys.v28469, maskMove86), (EN.Certificate.SharedKeys.v28524, maskMove55), (EN.Certificate.SharedKeys.v28579, maskMove73), (EN.Certificate.SharedKeys.v28645, maskMove56), (EN.Certificate.SharedKeys.v28700, maskMove82), (EN.Certificate.SharedKeys.v28766, maskMove57), (EN.Certificate.SharedKeys.v28832, maskMove74), (EN.Certificate.SharedKeys.v28910, maskMove58)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex5 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-5636949) 67108864, #[(⟨6, 694, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2422, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2937, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05163, maskMove26), (EN.Certificate.SharedKeys.v16296, maskMove27), (EN.Certificate.SharedKeys.v16957, maskMove28), (EN.Certificate.SharedKeys.v17048, maskMove29), (EN.Certificate.SharedKeys.v18539, maskMove30), (EN.Certificate.SharedKeys.v18142, maskMove31), (EN.Certificate.SharedKeys.v18875, maskMove32), (EN.Certificate.SharedKeys.v21975, maskMove33), (EN.Certificate.SharedKeys.v22596, maskMove34), (EN.Certificate.SharedKeys.v18240, maskMove35), (EN.Certificate.SharedKeys.v22209, maskMove36), (EN.Certificate.SharedKeys.v19082, maskMove37), (EN.Certificate.SharedKeys.v22787, maskMove38), (EN.Certificate.SharedKeys.v25685, maskMove39), (EN.Certificate.SharedKeys.v25897, maskMove40), (EN.Certificate.SharedKeys.v26047, maskMove41), (EN.Certificate.SharedKeys.v26809, maskMove42), (EN.Certificate.SharedKeys.v24155, maskMove43), (EN.Certificate.SharedKeys.v24223, maskMove44), (EN.Certificate.SharedKeys.v24733, maskMove45), (EN.Certificate.SharedKeys.v26440, maskMove46), (EN.Certificate.SharedKeys.v26510, maskMove47), (EN.Certificate.SharedKeys.v26620, maskMove48), (EN.Certificate.SharedKeys.v28127, maskMove49), (EN.Certificate.SharedKeys.v28248, maskMove50), (EN.Certificate.SharedKeys.v27434, maskMove51), (EN.Certificate.SharedKeys.v28307, maskMove52), (EN.Certificate.SharedKeys.v27743, maskMove53), (EN.Certificate.SharedKeys.v28425, maskMove54), (EN.Certificate.SharedKeys.v28525, maskMove55), (EN.Certificate.SharedKeys.v28646, maskMove56), (EN.Certificate.SharedKeys.v28767, maskMove57), (EN.Certificate.SharedKeys.v28911, maskMove58)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-4905669) 67108864, #[(⟨6, 694, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2546, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6890, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05162, maskMove26), (EN.Certificate.SharedKeys.v16425, maskMove59), (EN.Certificate.SharedKeys.v16957, maskMove28), (EN.Certificate.SharedKeys.v18401, maskMove90), (EN.Certificate.SharedKeys.v18539, maskMove30), (EN.Certificate.SharedKeys.v18449, maskMove61), (EN.Certificate.SharedKeys.v18875, maskMove32), (EN.Certificate.SharedKeys.v22539, maskMove91), (EN.Certificate.SharedKeys.v22596, maskMove34), (EN.Certificate.SharedKeys.v22066, maskMove63), (EN.Certificate.SharedKeys.v22209, maskMove36), (EN.Certificate.SharedKeys.v22695, maskMove64), (EN.Certificate.SharedKeys.v22787, maskMove38), (EN.Certificate.SharedKeys.v25850, maskMove65), (EN.Certificate.SharedKeys.v25897, maskMove40), (EN.Certificate.SharedKeys.v26743, maskMove66), (EN.Certificate.SharedKeys.v26809, maskMove42), (EN.Certificate.SharedKeys.v22161, maskMove67), (EN.Certificate.SharedKeys.v24223, maskMove44), (EN.Certificate.SharedKeys.v25757, maskMove68), (EN.Certificate.SharedKeys.v26440, maskMove46), (EN.Certificate.SharedKeys.v26080, maskMove69), (EN.Certificate.SharedKeys.v26620, maskMove48), (EN.Certificate.SharedKeys.v28182, maskMove70), (EN.Certificate.SharedKeys.v28248, maskMove50), (EN.Certificate.SharedKeys.v28276, maskMove71), (EN.Certificate.SharedKeys.v28307, maskMove52), (EN.Certificate.SharedKeys.v28359, maskMove72), (EN.Certificate.SharedKeys.v28425, maskMove54), (EN.Certificate.SharedKeys.v28580, maskMove73), (EN.Certificate.SharedKeys.v28646, maskMove56), (EN.Certificate.SharedKeys.v28833, maskMove74), (EN.Certificate.SharedKeys.v28911, maskMove58)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (675381) 16777216, #[(⟨6, 694, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 4, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2859, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2937, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6890, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05161, maskMove26), (EN.Certificate.SharedKeys.v16720, maskMove75), (EN.Certificate.SharedKeys.v17048, maskMove29), (EN.Certificate.SharedKeys.v18401, maskMove90), (EN.Certificate.SharedKeys.v18539, maskMove30), (EN.Certificate.SharedKeys.v21839, maskMove76), (EN.Certificate.SharedKeys.v21975, maskMove33), (EN.Certificate.SharedKeys.v22539, maskMove91), (EN.Certificate.SharedKeys.v22596, maskMove34), (EN.Certificate.SharedKeys.v18952, maskMove77), (EN.Certificate.SharedKeys.v19082, maskMove37), (EN.Certificate.SharedKeys.v22695, maskMove64), (EN.Certificate.SharedKeys.v22787, maskMove38), (EN.Certificate.SharedKeys.v26005, maskMove78), (EN.Certificate.SharedKeys.v26047, maskMove41), (EN.Certificate.SharedKeys.v26743, maskMove66), (EN.Certificate.SharedKeys.v26809, maskMove42), (EN.Certificate.SharedKeys.v24509, maskMove79), (EN.Certificate.SharedKeys.v24733, maskMove45), (EN.Certificate.SharedKeys.v25757, maskMove68), (EN.Certificate.SharedKeys.v26440, maskMove46), (EN.Certificate.SharedKeys.v28093, maskMove80), (EN.Certificate.SharedKeys.v28127, maskMove49), (EN.Certificate.SharedKeys.v28182, maskMove70), (EN.Certificate.SharedKeys.v28248, maskMove50), (EN.Certificate.SharedKeys.v27498, maskMove81), (EN.Certificate.SharedKeys.v27743, maskMove53), (EN.Certificate.SharedKeys.v28359, maskMove72), (EN.Certificate.SharedKeys.v28425, maskMove54), (EN.Certificate.SharedKeys.v28701, maskMove82), (EN.Certificate.SharedKeys.v28767, maskMove57), (EN.Certificate.SharedKeys.v28833, maskMove74), (EN.Certificate.SharedKeys.v28911, maskMove58)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (2768701) 67108864, #[(⟨6, 694, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6821, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05160, maskMove26), (EN.Certificate.SharedKeys.v17938, maskMove83), (EN.Certificate.SharedKeys.v18142, maskMove31), (EN.Certificate.SharedKeys.v18449, maskMove61), (EN.Certificate.SharedKeys.v18875, maskMove32), (EN.Certificate.SharedKeys.v21839, maskMove76), (EN.Certificate.SharedKeys.v21975, maskMove33), (EN.Certificate.SharedKeys.v22539, maskMove91), (EN.Certificate.SharedKeys.v22596, maskMove34), (EN.Certificate.SharedKeys.v25629, maskMove92), (EN.Certificate.SharedKeys.v25685, maskMove39), (EN.Certificate.SharedKeys.v25850, maskMove65), (EN.Certificate.SharedKeys.v25897, maskMove40), (EN.Certificate.SharedKeys.v26005, maskMove78), (EN.Certificate.SharedKeys.v26047, maskMove41), (EN.Certificate.SharedKeys.v26743, maskMove66), (EN.Certificate.SharedKeys.v26809, maskMove42), (EN.Certificate.SharedKeys.v25966, maskMove85), (EN.Certificate.SharedKeys.v26510, maskMove47), (EN.Certificate.SharedKeys.v26080, maskMove69), (EN.Certificate.SharedKeys.v26620, maskMove48), (EN.Certificate.SharedKeys.v28093, maskMove80), (EN.Certificate.SharedKeys.v28127, maskMove49), (EN.Certificate.SharedKeys.v28182, maskMove70), (EN.Certificate.SharedKeys.v28248, maskMove50), (EN.Certificate.SharedKeys.v28470, maskMove86), (EN.Certificate.SharedKeys.v28525, maskMove55), (EN.Certificate.SharedKeys.v28580, maskMove73), (EN.Certificate.SharedKeys.v28646, maskMove56), (EN.Certificate.SharedKeys.v28701, maskMove82), (EN.Certificate.SharedKeys.v28767, maskMove57), (EN.Certificate.SharedKeys.v28833, maskMove74), (EN.Certificate.SharedKeys.v28911, maskMove58)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (1797125) 67108864, #[(⟨6, 694, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6826, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05159, maskMove26), (EN.Certificate.SharedKeys.v18005, maskMove87), (EN.Certificate.SharedKeys.v18240, maskMove35), (EN.Certificate.SharedKeys.v22066, maskMove63), (EN.Certificate.SharedKeys.v22209, maskMove36), (EN.Certificate.SharedKeys.v18952, maskMove77), (EN.Certificate.SharedKeys.v19082, maskMove37), (EN.Certificate.SharedKeys.v22695, maskMove64), (EN.Certificate.SharedKeys.v22787, maskMove38), (EN.Certificate.SharedKeys.v25629, maskMove92), (EN.Certificate.SharedKeys.v25685, maskMove39), (EN.Certificate.SharedKeys.v25850, maskMove65), (EN.Certificate.SharedKeys.v25897, maskMove40), (EN.Certificate.SharedKeys.v26005, maskMove78), (EN.Certificate.SharedKeys.v26047, maskMove41), (EN.Certificate.SharedKeys.v26743, maskMove66), (EN.Certificate.SharedKeys.v26809, maskMove42), (EN.Certificate.SharedKeys.v27409, maskMove88), (EN.Certificate.SharedKeys.v27434, maskMove51), (EN.Certificate.SharedKeys.v28276, maskMove71), (EN.Certificate.SharedKeys.v28307, maskMove52), (EN.Certificate.SharedKeys.v27498, maskMove81), (EN.Certificate.SharedKeys.v27743, maskMove53), (EN.Certificate.SharedKeys.v28359, maskMove72), (EN.Certificate.SharedKeys.v28425, maskMove54), (EN.Certificate.SharedKeys.v28470, maskMove86), (EN.Certificate.SharedKeys.v28525, maskMove55), (EN.Certificate.SharedKeys.v28580, maskMove73), (EN.Certificate.SharedKeys.v28646, maskMove56), (EN.Certificate.SharedKeys.v28701, maskMove82), (EN.Certificate.SharedKeys.v28767, maskMove57), (EN.Certificate.SharedKeys.v28833, maskMove74), (EN.Certificate.SharedKeys.v28911, maskMove58)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex4 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-4507667) 67108864, #[(⟨6, 694, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39524, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05158, maskMove26), (EN.Certificate.SharedKeys.v21788, maskMove93), (EN.Certificate.SharedKeys.v24155, maskMove43), (EN.Certificate.SharedKeys.v22161, maskMove67), (EN.Certificate.SharedKeys.v24223, maskMove44), (EN.Certificate.SharedKeys.v24509, maskMove79), (EN.Certificate.SharedKeys.v24733, maskMove45), (EN.Certificate.SharedKeys.v25757, maskMove68), (EN.Certificate.SharedKeys.v26440, maskMove46), (EN.Certificate.SharedKeys.v25966, maskMove85), (EN.Certificate.SharedKeys.v26510, maskMove47), (EN.Certificate.SharedKeys.v26080, maskMove69), (EN.Certificate.SharedKeys.v26620, maskMove48), (EN.Certificate.SharedKeys.v28093, maskMove80), (EN.Certificate.SharedKeys.v28127, maskMove49), (EN.Certificate.SharedKeys.v28182, maskMove70), (EN.Certificate.SharedKeys.v28248, maskMove50), (EN.Certificate.SharedKeys.v27409, maskMove88), (EN.Certificate.SharedKeys.v27434, maskMove51), (EN.Certificate.SharedKeys.v28276, maskMove71), (EN.Certificate.SharedKeys.v28307, maskMove52), (EN.Certificate.SharedKeys.v27498, maskMove81), (EN.Certificate.SharedKeys.v27743, maskMove53), (EN.Certificate.SharedKeys.v28359, maskMove72), (EN.Certificate.SharedKeys.v28425, maskMove54), (EN.Certificate.SharedKeys.v28470, maskMove86), (EN.Certificate.SharedKeys.v28525, maskMove55), (EN.Certificate.SharedKeys.v28580, maskMove73), (EN.Certificate.SharedKeys.v28646, maskMove56), (EN.Certificate.SharedKeys.v28701, maskMove82), (EN.Certificate.SharedKeys.v28767, maskMove57), (EN.Certificate.SharedKeys.v28833, maskMove74), (EN.Certificate.SharedKeys.v28911, maskMove58)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex5 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 3), (1, 2), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (3361291) 67108864, #[(⟨4, 15, 2, 3, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 2, 3, #[1, 0, 1, 0]⟩, -1), (⟨5, 31, 2, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 3, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 3, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 207, 0, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 2, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 3, 7, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00438, maskMove94), (EN.Certificate.SharedKeys.v00975, maskMove95), (EN.Certificate.SharedKeys.v01642, maskMove96), (EN.Certificate.SharedKeys.v01646, maskMove97), (EN.Certificate.SharedKeys.v02378, maskMove98), (EN.Certificate.SharedKeys.v02480, maskMove99), (EN.Certificate.SharedKeys.v02980, maskMove100), (EN.Certificate.SharedKeys.v02989, maskMove101), (EN.Certificate.SharedKeys.v03495, maskMove102)]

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
  replayPatternAt 2 ⟨15, (0, 3), (1, 2), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-17645233) 67108864, #[(⟨4, 15, 2, 3, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 2, 3, #[0, 0, 2, 0]⟩, -1), (⟨5, 59, 1, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 3, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 2, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 3, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 3, 7, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00429, maskMove94), (EN.Certificate.SharedKeys.v01232, maskMove103), (EN.Certificate.SharedKeys.v01646, maskMove97), (EN.Certificate.SharedKeys.v02171, maskMove104), (EN.Certificate.SharedKeys.v02378, maskMove98), (EN.Certificate.SharedKeys.v02685, maskMove105), (EN.Certificate.SharedKeys.v02989, maskMove101), (EN.Certificate.SharedKeys.v03249, maskMove106), (EN.Certificate.SharedKeys.v03495, maskMove102)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05104
end
