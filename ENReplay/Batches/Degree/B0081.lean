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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P005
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
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCompact.Counts3Part000
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015
public import ENReplay.Keys.P001
public import ENReplay.Keys.P002
public import ENReplay.Keys.P003
public import ENReplay.Keys.P004
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059
public import ENReplay.Keys.P009
public import ENReplay.Keys.P020
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695
public import ENReplay.Keys.P015
public import ENReplay.Keys.P021
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P049

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows05184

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
  witness := ⟨#[3, 1, 5, 0, 2, 4], #[3, 1, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 25209
  destination := 5941
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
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
  witness := ⟨#[1, 2, 4, 3, 5, 0], #[5, 0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 4
  source := 27241
  destination := 5948
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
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
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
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
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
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
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 19321
  destination := 5943
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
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
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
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
  level := 4
  source := 694
  destination := 694
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 2422
  destination := 2422
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 3446
  destination := 2926
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 18806
  destination := 2937
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 19830
  destination := 6894
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 133494
  destination := 6830
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 134518
  destination := 7086
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 149878
  destination := 39534
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 150902
  destination := 39662
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 526710
  destination := 6841
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 527734
  destination := 39541
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 543094
  destination := 7093
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 544118
  destination := 39667
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 657782
  destination := 43821
  witness := ⟨#[0, 5, 1, 4, 2, 6, 3], #[0, 2, 4, 6, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 658806
  destination := 43885
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 674166
  destination := 43891
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 675190
  destination := 44013
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1050998
  destination := 41954
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1052022
  destination := 41958
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1067382
  destination := 42221
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1068406
  destination := 44006
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1182070
  destination := 44008
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1183094
  destination := 44010
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1198454
  destination := 44461
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1199478
  destination := 44463
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1575286
  destination := 44339
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1576310
  destination := 44467
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1591670
  destination := 44403
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1592694
  destination := 44471
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1706358
  destination := 44473
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1707382
  destination := 44475
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1722742
  destination := 44477
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 1723766
  destination := 44479
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 3414
  destination := 2546
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 19798
  destination := 6890
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 134486
  destination := 6892
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 150870
  destination := 39658
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 527702
  destination := 39537
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 544086
  destination := 39665
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 658774
  destination := 43884
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 675158
  destination := 44012
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1051990
  destination := 39540
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1068374
  destination := 43878
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1183062
  destination := 43892
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1199446
  destination := 44462
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1576278
  destination := 44466
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1592662
  destination := 44470
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1707350
  destination := 44474
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1723734
  destination := 44478
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 18774
  destination := 2859
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 149846
  destination := 39526
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 543062
  destination := 7089
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 674134
  destination := 43889
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1067350
  destination := 42101
  witness := ⟨#[1, 3, 0, 6, 4, 2, 5], #[2, 0, 5, 1, 4, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 1198422
  destination := 44460
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1591638
  destination := 44341
  witness := ⟨#[1, 5, 0, 6, 2, 4, 3], #[2, 0, 4, 6, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1722710
  destination := 44476
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 133462
  destination := 6821
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 657750
  destination := 43814
  witness := ⟨#[0, 4, 3, 2, 1, 6, 5], #[0, 4, 3, 2, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 1182038
  destination := 43888
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 1706326
  destination := 44472
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 526678
  destination := 6826
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 1575254
  destination := 44337
  witness := ⟨#[1, 5, 0, 6, 2, 4, 3], #[2, 0, 4, 6, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 1050966
  destination := 39524
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 25193
  destination := 1881
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 25465
  destination := 5943
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 27241
  destination := 5948
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 4
  source := 27497
  destination := 5950
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 4
  source := 17017
  destination := 5907
  witness := ⟨#[2, 0, 1, 5, 3, 4], #[1, 2, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 4
  source := 19065
  destination := 5941
  witness := ⟨#[2, 1, 0, 5, 4, 3], #[2, 1, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 4
  source := 19321
  destination := 5943
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (1957491) 67108864, #[(⟨5, 185, 3, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 185, 3, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 694, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1788, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5873, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5948, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5950, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01906, maskMove0), (EN.Certificate.SharedKeys.v05198, maskMove1), (EN.Certificate.SharedKeys.v06303, maskMove2), (EN.Certificate.SharedKeys.v07213, maskMove3), (EN.Certificate.SharedKeys.v08765, maskMove4), (EN.Certificate.SharedKeys.v08574, maskMove5), (EN.Certificate.SharedKeys.v09128, maskMove6), (EN.Certificate.SharedKeys.v11967, maskMove7), (EN.Certificate.SharedKeys.v12064, maskMove8), (EN.Certificate.SharedKeys.v09606, maskMove9), (EN.Certificate.SharedKeys.v12570, maskMove10), (EN.Certificate.SharedKeys.v10049, maskMove11), (EN.Certificate.SharedKeys.v12738, maskMove12), (EN.Certificate.SharedKeys.v12820, maskMove13), (EN.Certificate.SharedKeys.v12987, maskMove14), (EN.Certificate.SharedKeys.v13129, maskMove15), (EN.Certificate.SharedKeys.v13346, maskMove16)]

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
  replayPatternAt 3 ⟨185, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-1475125) 33554432, #[(⟨5, 185, 3, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 185, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 633, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1788, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5907, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5941, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01914, maskMove0), (EN.Certificate.SharedKeys.v04517, maskMove17), (EN.Certificate.SharedKeys.v06140, maskMove18), (EN.Certificate.SharedKeys.v06301, maskMove19), (EN.Certificate.SharedKeys.v08763, maskMove20), (EN.Certificate.SharedKeys.v06303, maskMove2), (EN.Certificate.SharedKeys.v08765, maskMove4), (EN.Certificate.SharedKeys.v09128, maskMove6), (EN.Certificate.SharedKeys.v12064, maskMove8), (EN.Certificate.SharedKeys.v12288, maskMove21), (EN.Certificate.SharedKeys.v12435, maskMove22), (EN.Certificate.SharedKeys.v12568, maskMove23), (EN.Certificate.SharedKeys.v12737, maskMove24), (EN.Certificate.SharedKeys.v12570, maskMove10), (EN.Certificate.SharedKeys.v12738, maskMove12), (EN.Certificate.SharedKeys.v12987, maskMove14), (EN.Certificate.SharedKeys.v13346, maskMove16)]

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
  replayPatternAt 3 ⟨185, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-1204833) 33554432, #[(⟨5, 185, 3, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 185, 3, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 663, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 923, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5873, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 926, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01910, maskMove0), (EN.Certificate.SharedKeys.v04837, maskMove25), (EN.Certificate.SharedKeys.v06140, maskMove18), (EN.Certificate.SharedKeys.v07210, maskMove26), (EN.Certificate.SharedKeys.v08763, maskMove20), (EN.Certificate.SharedKeys.v07213, maskMove3), (EN.Certificate.SharedKeys.v08765, maskMove4), (EN.Certificate.SharedKeys.v11967, maskMove7), (EN.Certificate.SharedKeys.v12064, maskMove8), (EN.Certificate.SharedKeys.v07278, maskMove27), (EN.Certificate.SharedKeys.v12435, maskMove22), (EN.Certificate.SharedKeys.v10045, maskMove28), (EN.Certificate.SharedKeys.v12737, maskMove24), (EN.Certificate.SharedKeys.v10049, maskMove11), (EN.Certificate.SharedKeys.v12738, maskMove12), (EN.Certificate.SharedKeys.v13129, maskMove15), (EN.Certificate.SharedKeys.v13346, maskMove16)]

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
  replayPatternAt 3 ⟨185, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-7530601) 33554432, #[(⟨5, 185, 3, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 185, 3, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 694, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1780, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1788, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5873, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01907, maskMove0), (EN.Certificate.SharedKeys.v05195, maskMove29), (EN.Certificate.SharedKeys.v06301, maskMove19), (EN.Certificate.SharedKeys.v07210, maskMove26), (EN.Certificate.SharedKeys.v08763, maskMove20), (EN.Certificate.SharedKeys.v08574, maskMove5), (EN.Certificate.SharedKeys.v09128, maskMove6), (EN.Certificate.SharedKeys.v11967, maskMove7), (EN.Certificate.SharedKeys.v12064, maskMove8), (EN.Certificate.SharedKeys.v09601, maskMove30), (EN.Certificate.SharedKeys.v12568, maskMove23), (EN.Certificate.SharedKeys.v10045, maskMove28), (EN.Certificate.SharedKeys.v12737, maskMove24), (EN.Certificate.SharedKeys.v12820, maskMove13), (EN.Certificate.SharedKeys.v12987, maskMove14), (EN.Certificate.SharedKeys.v13129, maskMove15), (EN.Certificate.SharedKeys.v13346, maskMove16)]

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
  replayPatternAt 3 ⟨185, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-84805) 67108864, #[(⟨5, 185, 3, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 185, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 760, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 926, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01905, maskMove0), (EN.Certificate.SharedKeys.v05971, maskMove31), (EN.Certificate.SharedKeys.v12288, maskMove21), (EN.Certificate.SharedKeys.v07278, maskMove27), (EN.Certificate.SharedKeys.v12435, maskMove22), (EN.Certificate.SharedKeys.v09601, maskMove30), (EN.Certificate.SharedKeys.v12568, maskMove23), (EN.Certificate.SharedKeys.v10045, maskMove28), (EN.Certificate.SharedKeys.v12737, maskMove24), (EN.Certificate.SharedKeys.v09606, maskMove9), (EN.Certificate.SharedKeys.v12570, maskMove10), (EN.Certificate.SharedKeys.v10049, maskMove11), (EN.Certificate.SharedKeys.v12738, maskMove12), (EN.Certificate.SharedKeys.v12820, maskMove13), (EN.Certificate.SharedKeys.v12987, maskMove14), (EN.Certificate.SharedKeys.v13129, maskMove15), (EN.Certificate.SharedKeys.v13346, maskMove16)]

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
  replayPatternAt 4 ⟨694, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-147217) 16777216, #[(⟨6, 694, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2422, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2937, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05198, maskMove32), (EN.Certificate.SharedKeys.v16301, maskMove33), (EN.Certificate.SharedKeys.v16966, maskMove34), (EN.Certificate.SharedKeys.v17055, maskMove35), (EN.Certificate.SharedKeys.v18551, maskMove36), (EN.Certificate.SharedKeys.v18149, maskMove37), (EN.Certificate.SharedKeys.v18882, maskMove38), (EN.Certificate.SharedKeys.v21982, maskMove39), (EN.Certificate.SharedKeys.v22605, maskMove40), (EN.Certificate.SharedKeys.v18249, maskMove41), (EN.Certificate.SharedKeys.v22223, maskMove42), (EN.Certificate.SharedKeys.v19097, maskMove43), (EN.Certificate.SharedKeys.v22808, maskMove44), (EN.Certificate.SharedKeys.v25694, maskMove45), (EN.Certificate.SharedKeys.v25917, maskMove46), (EN.Certificate.SharedKeys.v26060, maskMove47), (EN.Certificate.SharedKeys.v26836, maskMove48), (EN.Certificate.SharedKeys.v24153, maskMove49), (EN.Certificate.SharedKeys.v24221, maskMove50), (EN.Certificate.SharedKeys.v24753, maskMove51), (EN.Certificate.SharedKeys.v26438, maskMove52), (EN.Certificate.SharedKeys.v26506, maskMove53), (EN.Certificate.SharedKeys.v26616, maskMove54), (EN.Certificate.SharedKeys.v28132, maskMove55), (EN.Certificate.SharedKeys.v28253, maskMove56), (EN.Certificate.SharedKeys.v27443, maskMove57), (EN.Certificate.SharedKeys.v28310, maskMove58), (EN.Certificate.SharedKeys.v27756, maskMove59), (EN.Certificate.SharedKeys.v28430, maskMove60), (EN.Certificate.SharedKeys.v28530, maskMove61), (EN.Certificate.SharedKeys.v28651, maskMove62), (EN.Certificate.SharedKeys.v28772, maskMove63), (EN.Certificate.SharedKeys.v28916, maskMove64)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨694, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-80289) 67108864, #[(⟨6, 694, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2546, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6890, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05197, maskMove32), (EN.Certificate.SharedKeys.v16421, maskMove65), (EN.Certificate.SharedKeys.v16966, maskMove34), (EN.Certificate.SharedKeys.v18400, maskMove66), (EN.Certificate.SharedKeys.v18551, maskMove36), (EN.Certificate.SharedKeys.v18446, maskMove67), (EN.Certificate.SharedKeys.v18882, maskMove38), (EN.Certificate.SharedKeys.v22538, maskMove68), (EN.Certificate.SharedKeys.v22605, maskMove40), (EN.Certificate.SharedKeys.v22075, maskMove69), (EN.Certificate.SharedKeys.v22223, maskMove42), (EN.Certificate.SharedKeys.v22707, maskMove70), (EN.Certificate.SharedKeys.v22808, maskMove44), (EN.Certificate.SharedKeys.v25861, maskMove71), (EN.Certificate.SharedKeys.v25917, maskMove46), (EN.Certificate.SharedKeys.v26770, maskMove72), (EN.Certificate.SharedKeys.v26836, maskMove48), (EN.Certificate.SharedKeys.v22160, maskMove73), (EN.Certificate.SharedKeys.v24221, maskMove50), (EN.Certificate.SharedKeys.v25755, maskMove74), (EN.Certificate.SharedKeys.v26438, maskMove52), (EN.Certificate.SharedKeys.v26078, maskMove75), (EN.Certificate.SharedKeys.v26616, maskMove54), (EN.Certificate.SharedKeys.v28187, maskMove76), (EN.Certificate.SharedKeys.v28253, maskMove56), (EN.Certificate.SharedKeys.v28279, maskMove77), (EN.Certificate.SharedKeys.v28310, maskMove58), (EN.Certificate.SharedKeys.v28364, maskMove78), (EN.Certificate.SharedKeys.v28430, maskMove60), (EN.Certificate.SharedKeys.v28585, maskMove79), (EN.Certificate.SharedKeys.v28651, maskMove62), (EN.Certificate.SharedKeys.v28838, maskMove80), (EN.Certificate.SharedKeys.v28916, maskMove64)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex1 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨694, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-13017) 4194304, #[(⟨6, 694, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2859, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2937, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6890, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05196, maskMove32), (EN.Certificate.SharedKeys.v16721, maskMove81), (EN.Certificate.SharedKeys.v17055, maskMove35), (EN.Certificate.SharedKeys.v18400, maskMove66), (EN.Certificate.SharedKeys.v18551, maskMove36), (EN.Certificate.SharedKeys.v21848, maskMove82), (EN.Certificate.SharedKeys.v21982, maskMove39), (EN.Certificate.SharedKeys.v22538, maskMove68), (EN.Certificate.SharedKeys.v22605, maskMove40), (EN.Certificate.SharedKeys.v18960, maskMove83), (EN.Certificate.SharedKeys.v19097, maskMove43), (EN.Certificate.SharedKeys.v22707, maskMove70), (EN.Certificate.SharedKeys.v22808, maskMove44), (EN.Certificate.SharedKeys.v26026, maskMove84), (EN.Certificate.SharedKeys.v26060, maskMove47), (EN.Certificate.SharedKeys.v26770, maskMove72), (EN.Certificate.SharedKeys.v26836, maskMove48), (EN.Certificate.SharedKeys.v24515, maskMove85), (EN.Certificate.SharedKeys.v24753, maskMove51), (EN.Certificate.SharedKeys.v25755, maskMove74), (EN.Certificate.SharedKeys.v26438, maskMove52), (EN.Certificate.SharedKeys.v28098, maskMove86), (EN.Certificate.SharedKeys.v28132, maskMove55), (EN.Certificate.SharedKeys.v28187, maskMove76), (EN.Certificate.SharedKeys.v28253, maskMove56), (EN.Certificate.SharedKeys.v27507, maskMove87), (EN.Certificate.SharedKeys.v27756, maskMove59), (EN.Certificate.SharedKeys.v28364, maskMove78), (EN.Certificate.SharedKeys.v28430, maskMove60), (EN.Certificate.SharedKeys.v28706, maskMove88), (EN.Certificate.SharedKeys.v28772, maskMove63), (EN.Certificate.SharedKeys.v28838, maskMove80), (EN.Certificate.SharedKeys.v28916, maskMove64)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex2 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨694, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-9165389) 67108864, #[(⟨6, 694, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6821, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05195, maskMove32), (EN.Certificate.SharedKeys.v17941, maskMove89), (EN.Certificate.SharedKeys.v18149, maskMove37), (EN.Certificate.SharedKeys.v18446, maskMove67), (EN.Certificate.SharedKeys.v18882, maskMove38), (EN.Certificate.SharedKeys.v21848, maskMove82), (EN.Certificate.SharedKeys.v21982, maskMove39), (EN.Certificate.SharedKeys.v22538, maskMove68), (EN.Certificate.SharedKeys.v22605, maskMove40), (EN.Certificate.SharedKeys.v25632, maskMove90), (EN.Certificate.SharedKeys.v25694, maskMove45), (EN.Certificate.SharedKeys.v25861, maskMove71), (EN.Certificate.SharedKeys.v25917, maskMove46), (EN.Certificate.SharedKeys.v26026, maskMove84), (EN.Certificate.SharedKeys.v26060, maskMove47), (EN.Certificate.SharedKeys.v26770, maskMove72), (EN.Certificate.SharedKeys.v26836, maskMove48), (EN.Certificate.SharedKeys.v25964, maskMove91), (EN.Certificate.SharedKeys.v26506, maskMove53), (EN.Certificate.SharedKeys.v26078, maskMove75), (EN.Certificate.SharedKeys.v26616, maskMove54), (EN.Certificate.SharedKeys.v28098, maskMove86), (EN.Certificate.SharedKeys.v28132, maskMove55), (EN.Certificate.SharedKeys.v28187, maskMove76), (EN.Certificate.SharedKeys.v28253, maskMove56), (EN.Certificate.SharedKeys.v28475, maskMove92), (EN.Certificate.SharedKeys.v28530, maskMove61), (EN.Certificate.SharedKeys.v28585, maskMove79), (EN.Certificate.SharedKeys.v28651, maskMove62), (EN.Certificate.SharedKeys.v28706, maskMove88), (EN.Certificate.SharedKeys.v28772, maskMove63), (EN.Certificate.SharedKeys.v28838, maskMove80), (EN.Certificate.SharedKeys.v28916, maskMove64)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex3 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨694, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (1490995) 33554432, #[(⟨6, 694, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6826, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05194, maskMove32), (EN.Certificate.SharedKeys.v18009, maskMove93), (EN.Certificate.SharedKeys.v18249, maskMove41), (EN.Certificate.SharedKeys.v22075, maskMove69), (EN.Certificate.SharedKeys.v22223, maskMove42), (EN.Certificate.SharedKeys.v18960, maskMove83), (EN.Certificate.SharedKeys.v19097, maskMove43), (EN.Certificate.SharedKeys.v22707, maskMove70), (EN.Certificate.SharedKeys.v22808, maskMove44), (EN.Certificate.SharedKeys.v25632, maskMove90), (EN.Certificate.SharedKeys.v25694, maskMove45), (EN.Certificate.SharedKeys.v25861, maskMove71), (EN.Certificate.SharedKeys.v25917, maskMove46), (EN.Certificate.SharedKeys.v26026, maskMove84), (EN.Certificate.SharedKeys.v26060, maskMove47), (EN.Certificate.SharedKeys.v26770, maskMove72), (EN.Certificate.SharedKeys.v26836, maskMove48), (EN.Certificate.SharedKeys.v27417, maskMove94), (EN.Certificate.SharedKeys.v27443, maskMove57), (EN.Certificate.SharedKeys.v28279, maskMove77), (EN.Certificate.SharedKeys.v28310, maskMove58), (EN.Certificate.SharedKeys.v27507, maskMove87), (EN.Certificate.SharedKeys.v27756, maskMove59), (EN.Certificate.SharedKeys.v28364, maskMove78), (EN.Certificate.SharedKeys.v28430, maskMove60), (EN.Certificate.SharedKeys.v28475, maskMove92), (EN.Certificate.SharedKeys.v28530, maskMove61), (EN.Certificate.SharedKeys.v28585, maskMove79), (EN.Certificate.SharedKeys.v28651, maskMove62), (EN.Certificate.SharedKeys.v28706, maskMove88), (EN.Certificate.SharedKeys.v28772, maskMove63), (EN.Certificate.SharedKeys.v28838, maskMove80), (EN.Certificate.SharedKeys.v28916, maskMove64)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex4 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨694, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (255825) 33554432, #[(⟨6, 694, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39524, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05193, maskMove32), (EN.Certificate.SharedKeys.v21792, maskMove95), (EN.Certificate.SharedKeys.v24153, maskMove49), (EN.Certificate.SharedKeys.v22160, maskMove73), (EN.Certificate.SharedKeys.v24221, maskMove50), (EN.Certificate.SharedKeys.v24515, maskMove85), (EN.Certificate.SharedKeys.v24753, maskMove51), (EN.Certificate.SharedKeys.v25755, maskMove74), (EN.Certificate.SharedKeys.v26438, maskMove52), (EN.Certificate.SharedKeys.v25964, maskMove91), (EN.Certificate.SharedKeys.v26506, maskMove53), (EN.Certificate.SharedKeys.v26078, maskMove75), (EN.Certificate.SharedKeys.v26616, maskMove54), (EN.Certificate.SharedKeys.v28098, maskMove86), (EN.Certificate.SharedKeys.v28132, maskMove55), (EN.Certificate.SharedKeys.v28187, maskMove76), (EN.Certificate.SharedKeys.v28253, maskMove56), (EN.Certificate.SharedKeys.v27417, maskMove94), (EN.Certificate.SharedKeys.v27443, maskMove57), (EN.Certificate.SharedKeys.v28279, maskMove77), (EN.Certificate.SharedKeys.v28310, maskMove58), (EN.Certificate.SharedKeys.v27507, maskMove87), (EN.Certificate.SharedKeys.v27756, maskMove59), (EN.Certificate.SharedKeys.v28364, maskMove78), (EN.Certificate.SharedKeys.v28430, maskMove60), (EN.Certificate.SharedKeys.v28475, maskMove92), (EN.Certificate.SharedKeys.v28530, maskMove61), (EN.Certificate.SharedKeys.v28585, maskMove79), (EN.Certificate.SharedKeys.v28651, maskMove62), (EN.Certificate.SharedKeys.v28706, maskMove88), (EN.Certificate.SharedKeys.v28772, maskMove63), (EN.Certificate.SharedKeys.v28838, maskMove80), (EN.Certificate.SharedKeys.v28916, maskMove64)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex5 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 4), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-622603) 33554432, #[(⟨5, 185, 3, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 185, 3, 4, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 694, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1788, 4, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5873, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 4, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 8, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5950, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 8, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01922, maskMove0), (EN.Certificate.SharedKeys.v05205, maskMove1), (EN.Certificate.SharedKeys.v06331, maskMove2), (EN.Certificate.SharedKeys.v07187, maskMove3), (EN.Certificate.SharedKeys.v08786, maskMove4), (EN.Certificate.SharedKeys.v08586, maskMove5), (EN.Certificate.SharedKeys.v09139, maskMove6), (EN.Certificate.SharedKeys.v11972, maskMove7), (EN.Certificate.SharedKeys.v12074, maskMove8), (EN.Certificate.SharedKeys.v09598, maskMove96), (EN.Certificate.SharedKeys.v12585, maskMove10), (EN.Certificate.SharedKeys.v09979, maskMove11), (EN.Certificate.SharedKeys.v12733, maskMove97), (EN.Certificate.SharedKeys.v12775, maskMove98), (EN.Certificate.SharedKeys.v12993, maskMove14), (EN.Certificate.SharedKeys.v13084, maskMove99), (EN.Certificate.SharedKeys.v13352, maskMove16)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 4), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-870879) 67108864, #[(⟨5, 185, 3, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 185, 3, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 633, 3, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 4, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 4, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1788, 4, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5907, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5941, 4, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 4, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 8, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 0, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 8, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01934, maskMove0), (EN.Certificate.SharedKeys.v04528, maskMove17), (EN.Certificate.SharedKeys.v06146, maskMove18), (EN.Certificate.SharedKeys.v06308, maskMove19), (EN.Certificate.SharedKeys.v08770, maskMove20), (EN.Certificate.SharedKeys.v06331, maskMove2), (EN.Certificate.SharedKeys.v08786, maskMove4), (EN.Certificate.SharedKeys.v09139, maskMove6), (EN.Certificate.SharedKeys.v12074, maskMove8), (EN.Certificate.SharedKeys.v12310, maskMove100), (EN.Certificate.SharedKeys.v12366, maskMove22), (EN.Certificate.SharedKeys.v12539, maskMove101), (EN.Certificate.SharedKeys.v12640, maskMove102), (EN.Certificate.SharedKeys.v12585, maskMove10), (EN.Certificate.SharedKeys.v12733, maskMove97), (EN.Certificate.SharedKeys.v12993, maskMove14), (EN.Certificate.SharedKeys.v13352, maskMove16)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 4), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (635279) 33554432, #[(⟨5, 185, 3, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 185, 3, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 663, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 923, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 4, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 4, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5873, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 926, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 4, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 4, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 0, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 8, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01929, maskMove0), (EN.Certificate.SharedKeys.v04805, maskMove25), (EN.Certificate.SharedKeys.v06146, maskMove18), (EN.Certificate.SharedKeys.v07124, maskMove26), (EN.Certificate.SharedKeys.v08770, maskMove20), (EN.Certificate.SharedKeys.v07187, maskMove3), (EN.Certificate.SharedKeys.v08786, maskMove4), (EN.Certificate.SharedKeys.v11972, maskMove7), (EN.Certificate.SharedKeys.v12074, maskMove8), (EN.Certificate.SharedKeys.v07236, maskMove27), (EN.Certificate.SharedKeys.v12366, maskMove22), (EN.Certificate.SharedKeys.v09849, maskMove28), (EN.Certificate.SharedKeys.v12640, maskMove102), (EN.Certificate.SharedKeys.v09979, maskMove11), (EN.Certificate.SharedKeys.v12733, maskMove97), (EN.Certificate.SharedKeys.v13084, maskMove99), (EN.Certificate.SharedKeys.v13352, maskMove16)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 4), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-3968919) 33554432, #[(⟨5, 185, 3, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 185, 3, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 694, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1780, 4, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1788, 4, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5873, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 8, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 0, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 8, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01925, maskMove0), (EN.Certificate.SharedKeys.v05097, maskMove29), (EN.Certificate.SharedKeys.v06308, maskMove19), (EN.Certificate.SharedKeys.v07124, maskMove26), (EN.Certificate.SharedKeys.v08770, maskMove20), (EN.Certificate.SharedKeys.v08586, maskMove5), (EN.Certificate.SharedKeys.v09139, maskMove6), (EN.Certificate.SharedKeys.v11972, maskMove7), (EN.Certificate.SharedKeys.v12074, maskMove8), (EN.Certificate.SharedKeys.v09528, maskMove30), (EN.Certificate.SharedKeys.v12539, maskMove101), (EN.Certificate.SharedKeys.v09849, maskMove28), (EN.Certificate.SharedKeys.v12640, maskMove102), (EN.Certificate.SharedKeys.v12775, maskMove98), (EN.Certificate.SharedKeys.v12993, maskMove14), (EN.Certificate.SharedKeys.v13084, maskMove99), (EN.Certificate.SharedKeys.v13352, maskMove16)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 4), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (629081) 33554432, #[(⟨5, 185, 3, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 185, 3, 4, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 760, 3, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 4, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5941, 4, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 4, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 4, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 8, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 2, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 0, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 8, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01921, maskMove0), (EN.Certificate.SharedKeys.v05983, maskMove31), (EN.Certificate.SharedKeys.v12310, maskMove100), (EN.Certificate.SharedKeys.v07236, maskMove27), (EN.Certificate.SharedKeys.v12366, maskMove22), (EN.Certificate.SharedKeys.v09528, maskMove30), (EN.Certificate.SharedKeys.v12539, maskMove101), (EN.Certificate.SharedKeys.v09849, maskMove28), (EN.Certificate.SharedKeys.v12640, maskMove102), (EN.Certificate.SharedKeys.v09598, maskMove96), (EN.Certificate.SharedKeys.v12585, maskMove10), (EN.Certificate.SharedKeys.v09979, maskMove11), (EN.Certificate.SharedKeys.v12733, maskMove97), (EN.Certificate.SharedKeys.v12775, maskMove98), (EN.Certificate.SharedKeys.v12993, maskMove14), (EN.Certificate.SharedKeys.v13084, maskMove99), (EN.Certificate.SharedKeys.v13352, maskMove16)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05184
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05200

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
  source := 2422
  destination := 2422
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 3446
  destination := 2926
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 18806
  destination := 2937
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 19830
  destination := 6894
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 133494
  destination := 6830
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 134518
  destination := 7086
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 149878
  destination := 39534
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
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
  source := 526710
  destination := 6841
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 527734
  destination := 39541
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 543094
  destination := 7093
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 544118
  destination := 39667
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 657782
  destination := 43821
  witness := ⟨#[0, 5, 1, 4, 2, 6, 3], #[0, 2, 4, 6, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 658806
  destination := 43885
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 674166
  destination := 43891
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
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
  source := 1050998
  destination := 41954
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1052022
  destination := 41958
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1067382
  destination := 42221
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1068406
  destination := 44006
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1182070
  destination := 44008
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1183094
  destination := 44010
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1198454
  destination := 44461
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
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
  source := 1575286
  destination := 44339
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1576310
  destination := 44467
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1591670
  destination := 44403
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1592694
  destination := 44471
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1706358
  destination := 44473
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1707382
  destination := 44475
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1722742
  destination := 44477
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
  source := 3414
  destination := 2546
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 19798
  destination := 6890
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 134486
  destination := 6892
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 150870
  destination := 39658
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 527702
  destination := 39537
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 544086
  destination := 39665
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 658774
  destination := 43884
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 675158
  destination := 44012
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1051990
  destination := 39540
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1068374
  destination := 43878
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1183062
  destination := 43892
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1199446
  destination := 44462
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1576278
  destination := 44466
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1592662
  destination := 44470
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1707350
  destination := 44474
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1723734
  destination := 44478
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 18774
  destination := 2859
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 149846
  destination := 39526
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 543062
  destination := 7089
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 674134
  destination := 43889
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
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
  source := 1198422
  destination := 44460
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1591638
  destination := 44341
  witness := ⟨#[1, 5, 0, 6, 2, 4, 3], #[2, 0, 4, 6, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1722710
  destination := 44476
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 133462
  destination := 6821
  witness := ⟨#[1, 2, 3, 0, 4, 5, 6], #[3, 0, 1, 2, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 657750
  destination := 43814
  witness := ⟨#[0, 4, 3, 2, 1, 6, 5], #[0, 4, 3, 2, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1182038
  destination := 43888
  witness := ⟨#[2, 0, 5, 1, 6, 3, 4], #[1, 3, 0, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1706326
  destination := 44472
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 526678
  destination := 6826
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1575254
  destination := 44337
  witness := ⟨#[1, 5, 0, 6, 2, 4, 3], #[2, 0, 4, 6, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1050966
  destination := 39524
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 1
  source := 7
  destination := 7
  witness := ⟨#[0, 1, 2], #[0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 2
  source := 43
  destination := 15
  witness := ⟨#[1, 2, 0, 3], #[2, 0, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 2
  source := 47
  destination := 31
  witness := ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 2
  source := 59
  destination := 31
  witness := ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 2
  source := 27
  destination := 15
  witness := ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 3
  source := 279
  destination := 59
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 3
  source := 287
  destination := 63
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 3
  source := 343
  destination := 187
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 3
  source := 351
  destination := 191
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 3
  source := 791
  destination := 221
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 3
  source := 799
  destination := 223
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 3
  source := 855
  destination := 254
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 3
  source := 863
  destination := 255
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 3
  source := 535
  destination := 185
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 3
  source := 543
  destination := 207
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 3
  source := 599
  destination := 221
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 3
  source := 607
  destination := 223
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 3
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 3
  source := 95
  destination := 63
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 3
  source := 87
  destination := 59
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 3
  source := 185
  destination := 185
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 8809
  destination := 694
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 8825
  destination := 762
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 9065
  destination := 923
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 9081
  destination := 1781
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 10857
  destination := 1780
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 10873
  destination := 1788
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 11113
  destination := 5873
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 11129
  destination := 5875
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 25193
  destination := 1881
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 25209
  destination := 5941
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 25449
  destination := 1885
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 4
  source := 25465
  destination := 5943
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 4
  source := 27241
  destination := 5948
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 4
  source := 27257
  destination := 5949
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 4
  source := 27497
  destination := 5950
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 4
  source := 27513
  destination := 5951
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 4
  source := 633
  destination := 633
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 4
  source := 889
  destination := 761
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 4
  source := 2681
  destination := 762
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 4
  source := 2937
  destination := 1781
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 4
  source := 17017
  destination := 5907
  witness := ⟨#[2, 0, 1, 5, 3, 4], #[1, 2, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 4
  source := 17273
  destination := 5911
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 4
  source := 19065
  destination := 5941
  witness := ⟨#[2, 1, 0, 5, 4, 3], #[2, 1, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 4
  source := 19321
  destination := 5943
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 4
  source := 873
  destination := 663
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 4
  source := 2921
  destination := 923
  witness := ⟨#[2, 0, 1, 5, 3, 4], #[1, 2, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 4
  source := 17257
  destination := 926
  witness := ⟨#[4, 0, 2, 3, 1, 5], #[1, 4, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove115 : CheckedMaskMove where
  level := 4
  source := 19305
  destination := 1885
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨694, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-1154409) 33554432, #[(⟨6, 694, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2422, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2937, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05205, maskMove0), (EN.Certificate.SharedKeys.v16302, maskMove1), (EN.Certificate.SharedKeys.v16967, maskMove2), (EN.Certificate.SharedKeys.v17054, maskMove3), (EN.Certificate.SharedKeys.v18553, maskMove4), (EN.Certificate.SharedKeys.v18150, maskMove5), (EN.Certificate.SharedKeys.v18883, maskMove6), (EN.Certificate.SharedKeys.v21983, maskMove7), (EN.Certificate.SharedKeys.v22607, maskMove8), (EN.Certificate.SharedKeys.v18247, maskMove9), (EN.Certificate.SharedKeys.v22218, maskMove10), (EN.Certificate.SharedKeys.v19094, maskMove11), (EN.Certificate.SharedKeys.v22802, maskMove12), (EN.Certificate.SharedKeys.v25689, maskMove13), (EN.Certificate.SharedKeys.v25918, maskMove14), (EN.Certificate.SharedKeys.v26059, maskMove15), (EN.Certificate.SharedKeys.v26837, maskMove16), (EN.Certificate.SharedKeys.v24157, maskMove17), (EN.Certificate.SharedKeys.v24224, maskMove18), (EN.Certificate.SharedKeys.v24751, maskMove19), (EN.Certificate.SharedKeys.v26442, maskMove20), (EN.Certificate.SharedKeys.v26513, maskMove21), (EN.Certificate.SharedKeys.v26623, maskMove22), (EN.Certificate.SharedKeys.v28133, maskMove23), (EN.Certificate.SharedKeys.v28254, maskMove24), (EN.Certificate.SharedKeys.v27442, maskMove25), (EN.Certificate.SharedKeys.v28311, maskMove26), (EN.Certificate.SharedKeys.v27755, maskMove27), (EN.Certificate.SharedKeys.v28431, maskMove28), (EN.Certificate.SharedKeys.v28531, maskMove29), (EN.Certificate.SharedKeys.v28652, maskMove30), (EN.Certificate.SharedKeys.v28773, maskMove31), (EN.Certificate.SharedKeys.v28917, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨694, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-1848687) 67108864, #[(⟨6, 694, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 7, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2546, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6890, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05204, maskMove0), (EN.Certificate.SharedKeys.v16426, maskMove33), (EN.Certificate.SharedKeys.v16967, maskMove2), (EN.Certificate.SharedKeys.v18402, maskMove34), (EN.Certificate.SharedKeys.v18553, maskMove4), (EN.Certificate.SharedKeys.v18450, maskMove35), (EN.Certificate.SharedKeys.v18883, maskMove6), (EN.Certificate.SharedKeys.v22540, maskMove36), (EN.Certificate.SharedKeys.v22607, maskMove8), (EN.Certificate.SharedKeys.v22073, maskMove37), (EN.Certificate.SharedKeys.v22218, maskMove10), (EN.Certificate.SharedKeys.v22704, maskMove38), (EN.Certificate.SharedKeys.v22802, maskMove12), (EN.Certificate.SharedKeys.v25863, maskMove39), (EN.Certificate.SharedKeys.v25918, maskMove14), (EN.Certificate.SharedKeys.v26771, maskMove40), (EN.Certificate.SharedKeys.v26837, maskMove16), (EN.Certificate.SharedKeys.v22165, maskMove41), (EN.Certificate.SharedKeys.v24224, maskMove18), (EN.Certificate.SharedKeys.v25760, maskMove42), (EN.Certificate.SharedKeys.v26442, maskMove20), (EN.Certificate.SharedKeys.v26083, maskMove43), (EN.Certificate.SharedKeys.v26623, maskMove22), (EN.Certificate.SharedKeys.v28188, maskMove44), (EN.Certificate.SharedKeys.v28254, maskMove24), (EN.Certificate.SharedKeys.v28280, maskMove45), (EN.Certificate.SharedKeys.v28311, maskMove26), (EN.Certificate.SharedKeys.v28365, maskMove46), (EN.Certificate.SharedKeys.v28431, maskMove28), (EN.Certificate.SharedKeys.v28586, maskMove47), (EN.Certificate.SharedKeys.v28652, maskMove30), (EN.Certificate.SharedKeys.v28839, maskMove48), (EN.Certificate.SharedKeys.v28917, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex1 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨694, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (1007557) 67108864, #[(⟨6, 694, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 7, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2859, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2937, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6890, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05203, maskMove0), (EN.Certificate.SharedKeys.v16711, maskMove49), (EN.Certificate.SharedKeys.v17054, maskMove3), (EN.Certificate.SharedKeys.v18402, maskMove34), (EN.Certificate.SharedKeys.v18553, maskMove4), (EN.Certificate.SharedKeys.v21849, maskMove50), (EN.Certificate.SharedKeys.v21983, maskMove7), (EN.Certificate.SharedKeys.v22540, maskMove36), (EN.Certificate.SharedKeys.v22607, maskMove8), (EN.Certificate.SharedKeys.v18959, maskMove51), (EN.Certificate.SharedKeys.v19094, maskMove11), (EN.Certificate.SharedKeys.v22704, maskMove38), (EN.Certificate.SharedKeys.v22802, maskMove12), (EN.Certificate.SharedKeys.v26020, maskMove52), (EN.Certificate.SharedKeys.v26059, maskMove15), (EN.Certificate.SharedKeys.v26771, maskMove40), (EN.Certificate.SharedKeys.v26837, maskMove16), (EN.Certificate.SharedKeys.v24505, maskMove53), (EN.Certificate.SharedKeys.v24751, maskMove19), (EN.Certificate.SharedKeys.v25760, maskMove42), (EN.Certificate.SharedKeys.v26442, maskMove20), (EN.Certificate.SharedKeys.v28099, maskMove54), (EN.Certificate.SharedKeys.v28133, maskMove23), (EN.Certificate.SharedKeys.v28188, maskMove44), (EN.Certificate.SharedKeys.v28254, maskMove24), (EN.Certificate.SharedKeys.v27493, maskMove55), (EN.Certificate.SharedKeys.v27755, maskMove27), (EN.Certificate.SharedKeys.v28365, maskMove46), (EN.Certificate.SharedKeys.v28431, maskMove28), (EN.Certificate.SharedKeys.v28707, maskMove56), (EN.Certificate.SharedKeys.v28773, maskMove31), (EN.Certificate.SharedKeys.v28839, maskMove48), (EN.Certificate.SharedKeys.v28917, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex2 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨694, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-233671) 8388608, #[(⟨6, 694, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6821, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05202, maskMove0), (EN.Certificate.SharedKeys.v17934, maskMove57), (EN.Certificate.SharedKeys.v18150, maskMove5), (EN.Certificate.SharedKeys.v18450, maskMove35), (EN.Certificate.SharedKeys.v18883, maskMove6), (EN.Certificate.SharedKeys.v21849, maskMove50), (EN.Certificate.SharedKeys.v21983, maskMove7), (EN.Certificate.SharedKeys.v22540, maskMove36), (EN.Certificate.SharedKeys.v22607, maskMove8), (EN.Certificate.SharedKeys.v25634, maskMove58), (EN.Certificate.SharedKeys.v25689, maskMove13), (EN.Certificate.SharedKeys.v25863, maskMove39), (EN.Certificate.SharedKeys.v25918, maskMove14), (EN.Certificate.SharedKeys.v26020, maskMove52), (EN.Certificate.SharedKeys.v26059, maskMove15), (EN.Certificate.SharedKeys.v26771, maskMove40), (EN.Certificate.SharedKeys.v26837, maskMove16), (EN.Certificate.SharedKeys.v25967, maskMove59), (EN.Certificate.SharedKeys.v26513, maskMove21), (EN.Certificate.SharedKeys.v26083, maskMove43), (EN.Certificate.SharedKeys.v26623, maskMove22), (EN.Certificate.SharedKeys.v28099, maskMove54), (EN.Certificate.SharedKeys.v28133, maskMove23), (EN.Certificate.SharedKeys.v28188, maskMove44), (EN.Certificate.SharedKeys.v28254, maskMove24), (EN.Certificate.SharedKeys.v28476, maskMove60), (EN.Certificate.SharedKeys.v28531, maskMove29), (EN.Certificate.SharedKeys.v28586, maskMove47), (EN.Certificate.SharedKeys.v28652, maskMove30), (EN.Certificate.SharedKeys.v28707, maskMove56), (EN.Certificate.SharedKeys.v28773, maskMove31), (EN.Certificate.SharedKeys.v28839, maskMove48), (EN.Certificate.SharedKeys.v28917, maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex3 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨694, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (347235) 16777216, #[(⟨6, 694, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6826, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05201, maskMove0), (EN.Certificate.SharedKeys.v18012, maskMove61), (EN.Certificate.SharedKeys.v18247, maskMove9), (EN.Certificate.SharedKeys.v22073, maskMove37), (EN.Certificate.SharedKeys.v22218, maskMove10), (EN.Certificate.SharedKeys.v18959, maskMove51), (EN.Certificate.SharedKeys.v19094, maskMove11), (EN.Certificate.SharedKeys.v22704, maskMove38), (EN.Certificate.SharedKeys.v22802, maskMove12), (EN.Certificate.SharedKeys.v25634, maskMove58), (EN.Certificate.SharedKeys.v25689, maskMove13), (EN.Certificate.SharedKeys.v25863, maskMove39), (EN.Certificate.SharedKeys.v25918, maskMove14), (EN.Certificate.SharedKeys.v26020, maskMove52), (EN.Certificate.SharedKeys.v26059, maskMove15), (EN.Certificate.SharedKeys.v26771, maskMove40), (EN.Certificate.SharedKeys.v26837, maskMove16), (EN.Certificate.SharedKeys.v27413, maskMove62), (EN.Certificate.SharedKeys.v27442, maskMove25), (EN.Certificate.SharedKeys.v28280, maskMove45), (EN.Certificate.SharedKeys.v28311, maskMove26), (EN.Certificate.SharedKeys.v27493, maskMove55), (EN.Certificate.SharedKeys.v27755, maskMove27), (EN.Certificate.SharedKeys.v28365, maskMove46), (EN.Certificate.SharedKeys.v28431, maskMove28), (EN.Certificate.SharedKeys.v28476, maskMove60), (EN.Certificate.SharedKeys.v28531, maskMove29), (EN.Certificate.SharedKeys.v28586, maskMove47), (EN.Certificate.SharedKeys.v28652, maskMove30), (EN.Certificate.SharedKeys.v28707, maskMove56), (EN.Certificate.SharedKeys.v28773, maskMove31), (EN.Certificate.SharedKeys.v28839, maskMove48), (EN.Certificate.SharedKeys.v28917, maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex4 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨694, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (2477) 1048576, #[(⟨6, 694, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 7, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39524, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05200, maskMove0), (EN.Certificate.SharedKeys.v21796, maskMove63), (EN.Certificate.SharedKeys.v24157, maskMove17), (EN.Certificate.SharedKeys.v22165, maskMove41), (EN.Certificate.SharedKeys.v24224, maskMove18), (EN.Certificate.SharedKeys.v24505, maskMove53), (EN.Certificate.SharedKeys.v24751, maskMove19), (EN.Certificate.SharedKeys.v25760, maskMove42), (EN.Certificate.SharedKeys.v26442, maskMove20), (EN.Certificate.SharedKeys.v25967, maskMove59), (EN.Certificate.SharedKeys.v26513, maskMove21), (EN.Certificate.SharedKeys.v26083, maskMove43), (EN.Certificate.SharedKeys.v26623, maskMove22), (EN.Certificate.SharedKeys.v28099, maskMove54), (EN.Certificate.SharedKeys.v28133, maskMove23), (EN.Certificate.SharedKeys.v28188, maskMove44), (EN.Certificate.SharedKeys.v28254, maskMove24), (EN.Certificate.SharedKeys.v27413, maskMove62), (EN.Certificate.SharedKeys.v27442, maskMove25), (EN.Certificate.SharedKeys.v28280, maskMove45), (EN.Certificate.SharedKeys.v28311, maskMove26), (EN.Certificate.SharedKeys.v27493, maskMove55), (EN.Certificate.SharedKeys.v27755, maskMove27), (EN.Certificate.SharedKeys.v28365, maskMove46), (EN.Certificate.SharedKeys.v28431, maskMove28), (EN.Certificate.SharedKeys.v28476, maskMove60), (EN.Certificate.SharedKeys.v28531, maskMove29), (EN.Certificate.SharedKeys.v28586, maskMove47), (EN.Certificate.SharedKeys.v28652, maskMove30), (EN.Certificate.SharedKeys.v28707, maskMove56), (EN.Certificate.SharedKeys.v28773, maskMove31), (EN.Certificate.SharedKeys.v28839, maskMove48), (EN.Certificate.SharedKeys.v28917, maskMove32)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex5 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 1), #[0, 1, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1270765) 67108864, #[(⟨3, 7, 0, 0, #[0, 1, 1]⟩, 1), (⟨3, 7, 0, 0, #[0, 1, 2]⟩, -1), (⟨4, 15, 3, 3, #[1, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[1, 1, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 1, 1, 0]⟩, -1), (⟨4, 63, 0, 0, #[0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00076, maskMove64), (EN.Certificate.SharedKeys.v00462, maskMove65), (EN.Certificate.SharedKeys.v00588, maskMove66), (EN.Certificate.SharedKeys.v00601, maskMove67), (EN.Certificate.SharedKeys.v00684, maskMove68)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 1), #[0, 1, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-447331) 16777216, #[(⟨3, 7, 0, 0, #[0, 1, 1]⟩, 1), (⟨3, 7, 0, 0, #[0, 2, 1]⟩, -1), (⟨4, 15, 0, 0, #[1, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[1, 1, 0, 0]⟩, -1), (⟨4, 31, 0, 0, #[0, 1, 0, 1]⟩, -1), (⟨4, 63, 0, 0, #[0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00079, maskMove64), (EN.Certificate.SharedKeys.v00292, maskMove69), (EN.Certificate.SharedKeys.v00531, maskMove70), (EN.Certificate.SharedKeys.v00601, maskMove67), (EN.Certificate.SharedKeys.v00684, maskMove68)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 1), #[0, 1, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-2633757) 67108864, #[(⟨3, 7, 0, 0, #[0, 1, 1]⟩, 1), (⟨3, 7, 0, 0, #[1, 1, 1]⟩, -1), (⟨4, 15, 0, 0, #[0, 1, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 1, 1, 0]⟩, -1), (⟨4, 31, 0, 0, #[0, 1, 0, 1]⟩, -1), (⟨4, 63, 0, 0, #[0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00085, maskMove64), (EN.Certificate.SharedKeys.v00282, maskMove71), (EN.Certificate.SharedKeys.v00531, maskMove70), (EN.Certificate.SharedKeys.v00588, maskMove66), (EN.Certificate.SharedKeys.v00684, maskMove68)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 1), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-166289) 33554432, #[(⟨4, 15, 0, 0, #[0, 0, 1, 1]⟩, 1), (⟨4, 15, 0, 0, #[0, 0, 2, 1]⟩, -1), (⟨5, 59, 1, 1, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 221, 3, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 63, 1, 1, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 191, 0, 0, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00277, maskMove71), (EN.Certificate.SharedKeys.v01173, maskMove72), (EN.Certificate.SharedKeys.v01531, maskMove73), (EN.Certificate.SharedKeys.v02035, maskMove74), (EN.Certificate.SharedKeys.v02280, maskMove75), (EN.Certificate.SharedKeys.v02729, maskMove76), (EN.Certificate.SharedKeys.v02931, maskMove77), (EN.Certificate.SharedKeys.v03093, maskMove78), (EN.Certificate.SharedKeys.v03339, maskMove79)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 1), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-7503) 2097152, #[(⟨4, 15, 0, 0, #[0, 0, 1, 1]⟩, 1), (⟨4, 15, 0, 0, #[0, 0, 1, 2]⟩, -1), (⟨5, 185, 4, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 207, 0, 0, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 221, 0, 0, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00275, maskMove71), (EN.Certificate.SharedKeys.v01971, maskMove80), (EN.Certificate.SharedKeys.v02424, maskMove81), (EN.Certificate.SharedKeys.v02556, maskMove82), (EN.Certificate.SharedKeys.v02789, maskMove83), (EN.Certificate.SharedKeys.v02729, maskMove76), (EN.Certificate.SharedKeys.v02931, maskMove77), (EN.Certificate.SharedKeys.v03093, maskMove78), (EN.Certificate.SharedKeys.v03339, maskMove79)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 1), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-62035) 2097152, #[(⟨4, 15, 0, 0, #[0, 0, 1, 1]⟩, 1), (⟨4, 15, 0, 0, #[1, 0, 1, 1]⟩, -1), (⟨5, 31, 0, 0, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 63, 1, 1, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 207, 0, 0, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 63, 0, 0, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 191, 0, 0, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00293, maskMove71), (EN.Certificate.SharedKeys.v00881, maskMove84), (EN.Certificate.SharedKeys.v01450, maskMove85), (EN.Certificate.SharedKeys.v01531, maskMove73), (EN.Certificate.SharedKeys.v02280, maskMove75), (EN.Certificate.SharedKeys.v02424, maskMove81), (EN.Certificate.SharedKeys.v02789, maskMove83), (EN.Certificate.SharedKeys.v02931, maskMove77), (EN.Certificate.SharedKeys.v03339, maskMove79)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 1), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-505217) 67108864, #[(⟨4, 15, 0, 0, #[0, 0, 1, 1]⟩, 1), (⟨4, 15, 0, 0, #[0, 1, 1, 1]⟩, -1), (⟨5, 59, 0, 0, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 221, 0, 0, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 63, 0, 0, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 191, 0, 0, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00283, maskMove71), (EN.Certificate.SharedKeys.v01112, maskMove86), (EN.Certificate.SharedKeys.v01450, maskMove85), (EN.Certificate.SharedKeys.v02035, maskMove74), (EN.Certificate.SharedKeys.v02280, maskMove75), (EN.Certificate.SharedKeys.v02556, maskMove82), (EN.Certificate.SharedKeys.v02789, maskMove83), (EN.Certificate.SharedKeys.v03093, maskMove78), (EN.Certificate.SharedKeys.v03339, maskMove79)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨185, (1, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-610889) 33554432, #[(⟨5, 185, 4, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 185, 4, 4, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 694, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1780, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1788, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5873, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5950, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01959, maskMove87), (EN.Certificate.SharedKeys.v05212, maskMove88), (EN.Certificate.SharedKeys.v06401, maskMove89), (EN.Certificate.SharedKeys.v07160, maskMove90), (EN.Certificate.SharedKeys.v08870, maskMove91), (EN.Certificate.SharedKeys.v08620, maskMove92), (EN.Certificate.SharedKeys.v09158, maskMove93), (EN.Certificate.SharedKeys.v11984, maskMove94), (EN.Certificate.SharedKeys.v12103, maskMove95), (EN.Certificate.SharedKeys.v09579, maskMove96), (EN.Certificate.SharedKeys.v12571, maskMove97), (EN.Certificate.SharedKeys.v09951, maskMove98), (EN.Certificate.SharedKeys.v12715, maskMove99), (EN.Certificate.SharedKeys.v12748, maskMove100), (EN.Certificate.SharedKeys.v13006, maskMove101), (EN.Certificate.SharedKeys.v13057, maskMove102), (EN.Certificate.SharedKeys.v13365, maskMove103)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨185, (1, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (775) 2097152, #[(⟨5, 185, 4, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 185, 4, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 633, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1788, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5907, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5941, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01971, maskMove87), (EN.Certificate.SharedKeys.v04540, maskMove104), (EN.Certificate.SharedKeys.v06165, maskMove105), (EN.Certificate.SharedKeys.v06336, maskMove106), (EN.Certificate.SharedKeys.v08805, maskMove107), (EN.Certificate.SharedKeys.v06401, maskMove89), (EN.Certificate.SharedKeys.v08870, maskMove91), (EN.Certificate.SharedKeys.v09158, maskMove93), (EN.Certificate.SharedKeys.v12103, maskMove95), (EN.Certificate.SharedKeys.v12287, maskMove108), (EN.Certificate.SharedKeys.v12336, maskMove109), (EN.Certificate.SharedKeys.v12517, maskMove110), (EN.Certificate.SharedKeys.v12587, maskMove111), (EN.Certificate.SharedKeys.v12571, maskMove97), (EN.Certificate.SharedKeys.v12715, maskMove99), (EN.Certificate.SharedKeys.v13006, maskMove101), (EN.Certificate.SharedKeys.v13365, maskMove103)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨185, (1, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (337181) 67108864, #[(⟨5, 185, 4, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 185, 4, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 663, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 923, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5873, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 926, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01966, maskMove87), (EN.Certificate.SharedKeys.v04785, maskMove112), (EN.Certificate.SharedKeys.v06165, maskMove105), (EN.Certificate.SharedKeys.v07098, maskMove113), (EN.Certificate.SharedKeys.v08805, maskMove107), (EN.Certificate.SharedKeys.v07160, maskMove90), (EN.Certificate.SharedKeys.v08870, maskMove91), (EN.Certificate.SharedKeys.v11984, maskMove94), (EN.Certificate.SharedKeys.v12103, maskMove95), (EN.Certificate.SharedKeys.v07217, maskMove114), (EN.Certificate.SharedKeys.v12336, maskMove109), (EN.Certificate.SharedKeys.v09800, maskMove115), (EN.Certificate.SharedKeys.v12587, maskMove111), (EN.Certificate.SharedKeys.v09951, maskMove98), (EN.Certificate.SharedKeys.v12715, maskMove99), (EN.Certificate.SharedKeys.v13057, maskMove102), (EN.Certificate.SharedKeys.v13365, maskMove103)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05200
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05216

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
  source := 2665
  destination := 694
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 2681
  destination := 762
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 4
  source := 2921
  destination := 923
  witness := ⟨#[2, 0, 1, 5, 3, 4], #[1, 2, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 4
  source := 2937
  destination := 1781
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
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
  source := 19049
  destination := 1881
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 19065
  destination := 5941
  witness := ⟨#[2, 1, 0, 5, 4, 3], #[2, 1, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 19305
  destination := 1885
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 19321
  destination := 5943
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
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
  source := 17001
  destination := 760
  witness := ⟨#[4, 1, 2, 3, 0, 5], #[4, 1, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 17017
  destination := 5907
  witness := ⟨#[2, 0, 1, 5, 3, 4], #[1, 2, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 17257
  destination := 926
  witness := ⟨#[4, 0, 2, 3, 1, 5], #[1, 4, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 17273
  destination := 5911
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 25193
  destination := 1881
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 25209
  destination := 5941
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 25449
  destination := 1885
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 25465
  destination := 5943
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 3
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 3
  source := 95
  destination := 63
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 3
  source := 287
  destination := 63
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 3
  source := 351
  destination := 191
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 3
  source := 543
  destination := 207
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 3
  source := 607
  destination := 223
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 3
  source := 799
  destination := 223
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 3
  source := 863
  destination := 255
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 3
  source := 279
  destination := 59
  witness := ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 3
  source := 343
  destination := 187
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 3
  source := 791
  destination := 221
  witness := ⟨#[1, 4, 0, 2, 3], #[2, 0, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 3
  source := 855
  destination := 254
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 3
  source := 87
  destination := 59
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 3
  source := 599
  destination := 221
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 3
  source := 535
  destination := 185
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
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
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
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
  witness := ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩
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
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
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
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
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
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 10347
  destination := 1749
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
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
  witness := ⟨#[1, 2, 3, 0, 4, 5, 6], #[3, 0, 1, 2, 4, 5, 6]⟩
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
  witness := ⟨#[2, 0, 5, 1, 6, 3, 4], #[1, 3, 0, 5, 6, 2, 4]⟩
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
  replayPatternAt 3 ⟨185, (1, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-264235) 67108864, #[(⟨5, 185, 4, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 185, 4, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 694, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1780, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1788, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5873, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01962, maskMove0), (EN.Certificate.SharedKeys.v05069, maskMove1), (EN.Certificate.SharedKeys.v06336, maskMove2), (EN.Certificate.SharedKeys.v07098, maskMove3), (EN.Certificate.SharedKeys.v08805, maskMove4), (EN.Certificate.SharedKeys.v08620, maskMove5), (EN.Certificate.SharedKeys.v09158, maskMove6), (EN.Certificate.SharedKeys.v11984, maskMove7), (EN.Certificate.SharedKeys.v12103, maskMove8), (EN.Certificate.SharedKeys.v09509, maskMove9), (EN.Certificate.SharedKeys.v12517, maskMove10), (EN.Certificate.SharedKeys.v09800, maskMove11), (EN.Certificate.SharedKeys.v12587, maskMove12), (EN.Certificate.SharedKeys.v12748, maskMove13), (EN.Certificate.SharedKeys.v13006, maskMove14), (EN.Certificate.SharedKeys.v13057, maskMove15), (EN.Certificate.SharedKeys.v13365, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨185, (1, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (112977) 67108864, #[(⟨5, 185, 4, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 185, 4, 4, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 760, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5941, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01958, maskMove0), (EN.Certificate.SharedKeys.v06027, maskMove17), (EN.Certificate.SharedKeys.v12287, maskMove18), (EN.Certificate.SharedKeys.v07217, maskMove19), (EN.Certificate.SharedKeys.v12336, maskMove20), (EN.Certificate.SharedKeys.v09509, maskMove9), (EN.Certificate.SharedKeys.v12517, maskMove10), (EN.Certificate.SharedKeys.v09800, maskMove11), (EN.Certificate.SharedKeys.v12587, maskMove12), (EN.Certificate.SharedKeys.v09579, maskMove21), (EN.Certificate.SharedKeys.v12571, maskMove22), (EN.Certificate.SharedKeys.v09951, maskMove23), (EN.Certificate.SharedKeys.v12715, maskMove24), (EN.Certificate.SharedKeys.v12748, maskMove13), (EN.Certificate.SharedKeys.v13006, maskMove14), (EN.Certificate.SharedKeys.v13057, maskMove15), (EN.Certificate.SharedKeys.v13365, maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 2 ⟨15, (1, 2), (1, 2), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-405629) 67108864, #[(⟨4, 15, 3, 3, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 3, 3, #[1, 0, 1, 0]⟩, -1), (⟨5, 31, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 4, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 207, 6, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 6, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 7, 7, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00462, maskMove25), (EN.Certificate.SharedKeys.v00989, maskMove26), (EN.Certificate.SharedKeys.v01663, maskMove27), (EN.Certificate.SharedKeys.v01667, maskMove28), (EN.Certificate.SharedKeys.v02394, maskMove29), (EN.Certificate.SharedKeys.v02494, maskMove30), (EN.Certificate.SharedKeys.v03056, maskMove31), (EN.Certificate.SharedKeys.v03065, maskMove32), (EN.Certificate.SharedKeys.v03511, maskMove33)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 2 ⟨15, (1, 2), (1, 2), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-850171) 33554432, #[(⟨4, 15, 3, 3, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 3, 3, #[0, 0, 2, 0]⟩, -1), (⟨5, 59, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 4, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 7, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 7, 7, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00453, maskMove25), (EN.Certificate.SharedKeys.v01177, maskMove34), (EN.Certificate.SharedKeys.v01667, maskMove28), (EN.Certificate.SharedKeys.v02208, maskMove35), (EN.Certificate.SharedKeys.v02394, maskMove29), (EN.Certificate.SharedKeys.v02732, maskMove36), (EN.Certificate.SharedKeys.v03065, maskMove32), (EN.Certificate.SharedKeys.v03265, maskMove37), (EN.Certificate.SharedKeys.v03511, maskMove33)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 2 ⟨15, (1, 2), (1, 2), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-473491) 67108864, #[(⟨4, 15, 3, 3, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 3, 3, #[0, 1, 1, 0]⟩, -1), (⟨5, 59, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 7, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 7, 7, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00456, maskMove25), (EN.Certificate.SharedKeys.v01168, maskMove38), (EN.Certificate.SharedKeys.v01663, maskMove27), (EN.Certificate.SharedKeys.v02208, maskMove35), (EN.Certificate.SharedKeys.v02394, maskMove29), (EN.Certificate.SharedKeys.v02718, maskMove39), (EN.Certificate.SharedKeys.v03056, maskMove31), (EN.Certificate.SharedKeys.v03265, maskMove37), (EN.Certificate.SharedKeys.v03511, maskMove33)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 2 ⟨15, (1, 2), (1, 2), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-3059563) 67108864, #[(⟨4, 15, 3, 3, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 3, 3, #[0, 0, 1, 1]⟩, -1), (⟨5, 185, 7, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 207, 6, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 7, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 7, 7, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00451, maskMove25), (EN.Certificate.SharedKeys.v02015, maskMove40), (EN.Certificate.SharedKeys.v02494, maskMove30), (EN.Certificate.SharedKeys.v02718, maskMove39), (EN.Certificate.SharedKeys.v03056, maskMove31), (EN.Certificate.SharedKeys.v02732, maskMove36), (EN.Certificate.SharedKeys.v03065, maskMove32), (EN.Certificate.SharedKeys.v03265, maskMove37), (EN.Certificate.SharedKeys.v03511, maskMove33)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-296701) 67108864, #[(⟨5, 59, 1, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 59, 1, 1, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 123, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 759, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 761, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1915, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01173, maskMove41), (EN.Certificate.SharedKeys.v04052, maskMove42), (EN.Certificate.SharedKeys.v04273, maskMove43), (EN.Certificate.SharedKeys.v05369, maskMove44), (EN.Certificate.SharedKeys.v05906, maskMove45), (EN.Certificate.SharedKeys.v06107, maskMove46), (EN.Certificate.SharedKeys.v06509, maskMove47), (EN.Certificate.SharedKeys.v08713, maskMove48), (EN.Certificate.SharedKeys.v08971, maskMove49), (EN.Certificate.SharedKeys.v05669, maskMove50), (EN.Certificate.SharedKeys.v06637, maskMove51), (EN.Certificate.SharedKeys.v08440, maskMove52), (EN.Certificate.SharedKeys.v09050, maskMove53), (EN.Certificate.SharedKeys.v09735, maskMove54), (EN.Certificate.SharedKeys.v10248, maskMove55), (EN.Certificate.SharedKeys.v10707, maskMove56), (EN.Certificate.SharedKeys.v10892, maskMove57)]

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
  replayPatternAt 3 ⟨59, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (246275) 33554432, #[(⟨5, 59, 1, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 59, 1, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 694, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 761, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1749, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1883, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1915, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01164, maskMove41), (EN.Certificate.SharedKeys.v05211, maskMove58), (EN.Certificate.SharedKeys.v06192, maskMove59), (EN.Certificate.SharedKeys.v05669, maskMove50), (EN.Certificate.SharedKeys.v06637, maskMove51), (EN.Certificate.SharedKeys.v08298, maskMove60), (EN.Certificate.SharedKeys.v08840, maskMove61), (EN.Certificate.SharedKeys.v08440, maskMove52), (EN.Certificate.SharedKeys.v09050, maskMove53), (EN.Certificate.SharedKeys.v09576, maskMove62), (EN.Certificate.SharedKeys.v09667, maskMove63), (EN.Certificate.SharedKeys.v09735, maskMove54), (EN.Certificate.SharedKeys.v10248, maskMove55), (EN.Certificate.SharedKeys.v10374, maskMove64), (EN.Certificate.SharedKeys.v10657, maskMove65), (EN.Certificate.SharedKeys.v10707, maskMove56), (EN.Certificate.SharedKeys.v10892, maskMove57)]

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
  replayPatternAt 3 ⟨59, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (105907) 67108864, #[(⟨5, 59, 1, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 59, 1, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 123, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 247, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 761, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 759, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1915, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1751, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01178, maskMove41), (EN.Certificate.SharedKeys.v03999, maskMove66), (EN.Certificate.SharedKeys.v04273, maskMove43), (EN.Certificate.SharedKeys.v05263, maskMove67), (EN.Certificate.SharedKeys.v05906, maskMove45), (EN.Certificate.SharedKeys.v05582, maskMove68), (EN.Certificate.SharedKeys.v06509, maskMove47), (EN.Certificate.SharedKeys.v08393, maskMove69), (EN.Certificate.SharedKeys.v08971, maskMove49), (EN.Certificate.SharedKeys.v06192, maskMove59), (EN.Certificate.SharedKeys.v06637, maskMove51), (EN.Certificate.SharedKeys.v08840, maskMove61), (EN.Certificate.SharedKeys.v09050, maskMove53), (EN.Certificate.SharedKeys.v09667, maskMove63), (EN.Certificate.SharedKeys.v10248, maskMove55), (EN.Certificate.SharedKeys.v10657, maskMove65), (EN.Certificate.SharedKeys.v10892, maskMove57)]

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
  replayPatternAt 3 ⟨59, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-602755) 67108864, #[(⟨5, 59, 1, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 59, 1, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 691, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 695, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 759, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01169, maskMove41), (EN.Certificate.SharedKeys.v04905, maskMove70), (EN.Certificate.SharedKeys.v05263, maskMove67), (EN.Certificate.SharedKeys.v05369, maskMove44), (EN.Certificate.SharedKeys.v05906, maskMove45), (EN.Certificate.SharedKeys.v08228, maskMove71), (EN.Certificate.SharedKeys.v08393, maskMove69), (EN.Certificate.SharedKeys.v08713, maskMove48), (EN.Certificate.SharedKeys.v08971, maskMove49), (EN.Certificate.SharedKeys.v08298, maskMove60), (EN.Certificate.SharedKeys.v08840, maskMove61), (EN.Certificate.SharedKeys.v08440, maskMove52), (EN.Certificate.SharedKeys.v09050, maskMove53), (EN.Certificate.SharedKeys.v10374, maskMove64), (EN.Certificate.SharedKeys.v10657, maskMove65), (EN.Certificate.SharedKeys.v10707, maskMove56), (EN.Certificate.SharedKeys.v10892, maskMove57)]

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
  replayPatternAt 3 ⟨59, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-17905) 8388608, #[(⟨5, 59, 1, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 59, 1, 1, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 694, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 761, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1883, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1915, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1749, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01166, maskMove41), (EN.Certificate.SharedKeys.v05109, maskMove72), (EN.Certificate.SharedKeys.v05582, maskMove68), (EN.Certificate.SharedKeys.v06107, maskMove46), (EN.Certificate.SharedKeys.v06509, maskMove47), (EN.Certificate.SharedKeys.v08228, maskMove71), (EN.Certificate.SharedKeys.v08393, maskMove69), (EN.Certificate.SharedKeys.v08713, maskMove48), (EN.Certificate.SharedKeys.v08971, maskMove49), (EN.Certificate.SharedKeys.v09576, maskMove62), (EN.Certificate.SharedKeys.v09667, maskMove63), (EN.Certificate.SharedKeys.v09735, maskMove54), (EN.Certificate.SharedKeys.v10248, maskMove55), (EN.Certificate.SharedKeys.v10374, maskMove64), (EN.Certificate.SharedKeys.v10657, maskMove65), (EN.Certificate.SharedKeys.v10707, maskMove56), (EN.Certificate.SharedKeys.v10892, maskMove57)]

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
  replayPatternAt 4 ⟨694, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-299295) 67108864, #[(⟨6, 694, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2422, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2937, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05212, maskMove73), (EN.Certificate.SharedKeys.v16303, maskMove74), (EN.Certificate.SharedKeys.v16968, maskMove75), (EN.Certificate.SharedKeys.v17052, maskMove76), (EN.Certificate.SharedKeys.v18556, maskMove77), (EN.Certificate.SharedKeys.v18152, maskMove78), (EN.Certificate.SharedKeys.v18884, maskMove79), (EN.Certificate.SharedKeys.v21985, maskMove80), (EN.Certificate.SharedKeys.v22610, maskMove81), (EN.Certificate.SharedKeys.v18246, maskMove82), (EN.Certificate.SharedKeys.v22216, maskMove83), (EN.Certificate.SharedKeys.v19092, maskMove84), (EN.Certificate.SharedKeys.v22799, maskMove85), (EN.Certificate.SharedKeys.v25686, maskMove86), (EN.Certificate.SharedKeys.v25919, maskMove87), (EN.Certificate.SharedKeys.v26057, maskMove88), (EN.Certificate.SharedKeys.v26838, maskMove89), (EN.Certificate.SharedKeys.v24172, maskMove90), (EN.Certificate.SharedKeys.v24235, maskMove91), (EN.Certificate.SharedKeys.v24750, maskMove92), (EN.Certificate.SharedKeys.v26457, maskMove93), (EN.Certificate.SharedKeys.v26541, maskMove94), (EN.Certificate.SharedKeys.v26651, maskMove95), (EN.Certificate.SharedKeys.v28134, maskMove96), (EN.Certificate.SharedKeys.v28255, maskMove97), (EN.Certificate.SharedKeys.v27440, maskMove98), (EN.Certificate.SharedKeys.v28310, maskMove99), (EN.Certificate.SharedKeys.v27753, maskMove100), (EN.Certificate.SharedKeys.v28432, maskMove101), (EN.Certificate.SharedKeys.v28532, maskMove102), (EN.Certificate.SharedKeys.v28653, maskMove103), (EN.Certificate.SharedKeys.v28774, maskMove104), (EN.Certificate.SharedKeys.v28918, maskMove105)]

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
  replayPatternAt 4 ⟨694, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-145637) 8388608, #[(⟨6, 694, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2546, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6890, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05211, maskMove73), (EN.Certificate.SharedKeys.v16436, maskMove106), (EN.Certificate.SharedKeys.v16968, maskMove75), (EN.Certificate.SharedKeys.v18404, maskMove107), (EN.Certificate.SharedKeys.v18556, maskMove77), (EN.Certificate.SharedKeys.v18464, maskMove108), (EN.Certificate.SharedKeys.v18884, maskMove79), (EN.Certificate.SharedKeys.v22543, maskMove109), (EN.Certificate.SharedKeys.v22610, maskMove81), (EN.Certificate.SharedKeys.v22072, maskMove110), (EN.Certificate.SharedKeys.v22216, maskMove83), (EN.Certificate.SharedKeys.v22702, maskMove111), (EN.Certificate.SharedKeys.v22799, maskMove85), (EN.Certificate.SharedKeys.v25864, maskMove112), (EN.Certificate.SharedKeys.v25919, maskMove87), (EN.Certificate.SharedKeys.v26772, maskMove113), (EN.Certificate.SharedKeys.v26838, maskMove89), (EN.Certificate.SharedKeys.v22180, maskMove114), (EN.Certificate.SharedKeys.v24235, maskMove91), (EN.Certificate.SharedKeys.v25780, maskMove115), (EN.Certificate.SharedKeys.v26457, maskMove93), (EN.Certificate.SharedKeys.v26103, maskMove116), (EN.Certificate.SharedKeys.v26651, maskMove95), (EN.Certificate.SharedKeys.v28189, maskMove117), (EN.Certificate.SharedKeys.v28255, maskMove97), (EN.Certificate.SharedKeys.v28279, maskMove118), (EN.Certificate.SharedKeys.v28310, maskMove99), (EN.Certificate.SharedKeys.v28366, maskMove119), (EN.Certificate.SharedKeys.v28432, maskMove101), (EN.Certificate.SharedKeys.v28587, maskMove120), (EN.Certificate.SharedKeys.v28653, maskMove103), (EN.Certificate.SharedKeys.v28840, maskMove121), (EN.Certificate.SharedKeys.v28918, maskMove105)]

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
  replayPatternAt 4 ⟨694, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (616691) 67108864, #[(⟨6, 694, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2859, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2937, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6890, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05210, maskMove73), (EN.Certificate.SharedKeys.v16707, maskMove122), (EN.Certificate.SharedKeys.v17052, maskMove76), (EN.Certificate.SharedKeys.v18404, maskMove107), (EN.Certificate.SharedKeys.v18556, maskMove77), (EN.Certificate.SharedKeys.v21852, maskMove123), (EN.Certificate.SharedKeys.v21985, maskMove80), (EN.Certificate.SharedKeys.v22543, maskMove109), (EN.Certificate.SharedKeys.v22610, maskMove81), (EN.Certificate.SharedKeys.v18958, maskMove124), (EN.Certificate.SharedKeys.v19092, maskMove84), (EN.Certificate.SharedKeys.v22702, maskMove111), (EN.Certificate.SharedKeys.v22799, maskMove85), (EN.Certificate.SharedKeys.v26017, maskMove125), (EN.Certificate.SharedKeys.v26057, maskMove88), (EN.Certificate.SharedKeys.v26772, maskMove113), (EN.Certificate.SharedKeys.v26838, maskMove89), (EN.Certificate.SharedKeys.v24501, maskMove126), (EN.Certificate.SharedKeys.v24750, maskMove92), (EN.Certificate.SharedKeys.v25780, maskMove115), (EN.Certificate.SharedKeys.v26457, maskMove93), (EN.Certificate.SharedKeys.v28100, maskMove127), (EN.Certificate.SharedKeys.v28134, maskMove96), (EN.Certificate.SharedKeys.v28189, maskMove117), (EN.Certificate.SharedKeys.v28255, maskMove97), (EN.Certificate.SharedKeys.v27489, maskMove128), (EN.Certificate.SharedKeys.v27753, maskMove100), (EN.Certificate.SharedKeys.v28366, maskMove119), (EN.Certificate.SharedKeys.v28432, maskMove101), (EN.Certificate.SharedKeys.v28708, maskMove129), (EN.Certificate.SharedKeys.v28774, maskMove104), (EN.Certificate.SharedKeys.v28840, maskMove121), (EN.Certificate.SharedKeys.v28918, maskMove105)]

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
  replayPatternAt 4 ⟨694, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-563665) 67108864, #[(⟨6, 694, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6821, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05209, maskMove73), (EN.Certificate.SharedKeys.v17929, maskMove130), (EN.Certificate.SharedKeys.v18152, maskMove78), (EN.Certificate.SharedKeys.v18464, maskMove108), (EN.Certificate.SharedKeys.v18884, maskMove79), (EN.Certificate.SharedKeys.v21852, maskMove123), (EN.Certificate.SharedKeys.v21985, maskMove80), (EN.Certificate.SharedKeys.v22543, maskMove109), (EN.Certificate.SharedKeys.v22610, maskMove81), (EN.Certificate.SharedKeys.v25637, maskMove131), (EN.Certificate.SharedKeys.v25686, maskMove86), (EN.Certificate.SharedKeys.v25864, maskMove112), (EN.Certificate.SharedKeys.v25919, maskMove87), (EN.Certificate.SharedKeys.v26017, maskMove125), (EN.Certificate.SharedKeys.v26057, maskMove88), (EN.Certificate.SharedKeys.v26772, maskMove113), (EN.Certificate.SharedKeys.v26838, maskMove89), (EN.Certificate.SharedKeys.v25978, maskMove132), (EN.Certificate.SharedKeys.v26541, maskMove94), (EN.Certificate.SharedKeys.v26103, maskMove116), (EN.Certificate.SharedKeys.v26651, maskMove95), (EN.Certificate.SharedKeys.v28100, maskMove127), (EN.Certificate.SharedKeys.v28134, maskMove96), (EN.Certificate.SharedKeys.v28189, maskMove117), (EN.Certificate.SharedKeys.v28255, maskMove97), (EN.Certificate.SharedKeys.v28477, maskMove133), (EN.Certificate.SharedKeys.v28532, maskMove102), (EN.Certificate.SharedKeys.v28587, maskMove120), (EN.Certificate.SharedKeys.v28653, maskMove103), (EN.Certificate.SharedKeys.v28708, maskMove129), (EN.Certificate.SharedKeys.v28774, maskMove104), (EN.Certificate.SharedKeys.v28840, maskMove121), (EN.Certificate.SharedKeys.v28918, maskMove105)]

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
  replayPatternAt 4 ⟨694, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-238543) 16777216, #[(⟨6, 694, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6826, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05208, maskMove73), (EN.Certificate.SharedKeys.v18018, maskMove134), (EN.Certificate.SharedKeys.v18246, maskMove82), (EN.Certificate.SharedKeys.v22072, maskMove110), (EN.Certificate.SharedKeys.v22216, maskMove83), (EN.Certificate.SharedKeys.v18958, maskMove124), (EN.Certificate.SharedKeys.v19092, maskMove84), (EN.Certificate.SharedKeys.v22702, maskMove111), (EN.Certificate.SharedKeys.v22799, maskMove85), (EN.Certificate.SharedKeys.v25637, maskMove131), (EN.Certificate.SharedKeys.v25686, maskMove86), (EN.Certificate.SharedKeys.v25864, maskMove112), (EN.Certificate.SharedKeys.v25919, maskMove87), (EN.Certificate.SharedKeys.v26017, maskMove125), (EN.Certificate.SharedKeys.v26057, maskMove88), (EN.Certificate.SharedKeys.v26772, maskMove113), (EN.Certificate.SharedKeys.v26838, maskMove89), (EN.Certificate.SharedKeys.v27410, maskMove135), (EN.Certificate.SharedKeys.v27440, maskMove98), (EN.Certificate.SharedKeys.v28279, maskMove118), (EN.Certificate.SharedKeys.v28310, maskMove99), (EN.Certificate.SharedKeys.v27489, maskMove128), (EN.Certificate.SharedKeys.v27753, maskMove100), (EN.Certificate.SharedKeys.v28366, maskMove119), (EN.Certificate.SharedKeys.v28432, maskMove101), (EN.Certificate.SharedKeys.v28477, maskMove133), (EN.Certificate.SharedKeys.v28532, maskMove102), (EN.Certificate.SharedKeys.v28587, maskMove120), (EN.Certificate.SharedKeys.v28653, maskMove103), (EN.Certificate.SharedKeys.v28708, maskMove129), (EN.Certificate.SharedKeys.v28774, maskMove104), (EN.Certificate.SharedKeys.v28840, maskMove121), (EN.Certificate.SharedKeys.v28918, maskMove105)]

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

end EN.Certificate.ReplayDegreeRows.Rows05216
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05232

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
  witness := ⟨#[3, 1, 2, 4, 5, 0, 6], #[5, 1, 2, 0, 3, 4, 6]⟩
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
  witness := ⟨#[2, 0, 5, 1, 6, 3, 4], #[1, 3, 0, 5, 6, 2, 4]⟩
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
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 3
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 3
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 3
  source := 319
  destination := 223
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 3
  source := 383
  destination := 255
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 3
  source := 575
  destination := 223
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 3
  source := 639
  destination := 255
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 3
  source := 831
  destination := 495
  witness := ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 3
  source := 895
  destination := 511
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 3
  source := 311
  destination := 187
  witness := ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 3
  source := 375
  destination := 223
  witness := ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 3
  source := 823
  destination := 254
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 3
  source := 887
  destination := 495
  witness := ⟨#[3, 0, 1, 2, 4], #[1, 2, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 3
  source := 119
  destination := 63
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 3
  source := 631
  destination := 223
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 3
  source := 567
  destination := 187
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 3
  source := 187
  destination := 187
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 4
  source := 875
  destination := 695
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 4
  source := 891
  destination := 763
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 4
  source := 2923
  destination := 955
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 4
  source := 2939
  destination := 1783
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 4
  source := 9067
  destination := 1781
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 9083
  destination := 1789
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 4
  source := 11115
  destination := 5875
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 4
  source := 11131
  destination := 5879
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 17259
  destination := 1885
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 17275
  destination := 5943
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 19307
  destination := 2013
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 19323
  destination := 6007
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 25451
  destination := 6010
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 25467
  destination := 6011
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 27499
  destination := 6014
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 27515
  destination := 6015
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 635
  destination := 635
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 2683
  destination := 763
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 8827
  destination := 766
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 10875
  destination := 1789
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 17019
  destination := 5911
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 19067
  destination := 5943
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 25211
  destination := 5949
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 27259
  destination := 6011
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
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
  source := 10859
  destination := 1781
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 19051
  destination := 1885
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 27243
  destination := 6010
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 8811
  destination := 758
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 25195
  destination := 5948
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 17003
  destination := 1780
  witness := ⟨#[3, 1, 2, 4, 0, 5], #[4, 1, 2, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 383
  destination := 255
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 2175
  destination := 703
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 2431
  destination := 767
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 8319
  destination := 703
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 8575
  destination := 767
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 10367
  destination := 1759
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 10623
  destination := 1791
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 16511
  destination := 927
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 16767
  destination := 959
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 18559
  destination := 1887
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 18815
  destination := 1919
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 24703
  destination := 1887
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 24959
  destination := 1919
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 26751
  destination := 2015
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 27007
  destination := 2047
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 2159
  destination := 695
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 2415
  destination := 763
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 4
  source := 10351
  destination := 1751
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 4
  source := 10607
  destination := 1789
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 4
  source := 18543
  destination := 1885
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 4
  source := 18799
  destination := 1917
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 4
  source := 26735
  destination := 2014
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 4
  source := 26991
  destination := 2046
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 4
  source := 367
  destination := 247
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 4
  source := 8559
  destination := 763
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 4
  source := 16751
  destination := 957
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 4
  source := 24943
  destination := 1917
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 4
  source := 8303
  destination := 695
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 4
  source := 24687
  destination := 1885
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 4
  source := 16495
  destination := 923
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 4
  source := 695
  destination := 695
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 5
  source := 2423
  destination := 2423
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 5
  source := 3447
  destination := 2927
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove115 : CheckedMaskMove where
  level := 5
  source := 18807
  destination := 2939
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove116 : CheckedMaskMove where
  level := 5
  source := 19831
  destination := 6895
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove117 : CheckedMaskMove where
  level := 5
  source := 133495
  destination := 6831
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove118 : CheckedMaskMove where
  level := 5
  source := 134519
  destination := 7087
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove119 : CheckedMaskMove where
  level := 5
  source := 149879
  destination := 39535
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove120 : CheckedMaskMove where
  level := 5
  source := 150903
  destination := 39663
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove121 : CheckedMaskMove where
  level := 5
  source := 526711
  destination := 6845
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove122 : CheckedMaskMove where
  level := 5
  source := 527735
  destination := 39543
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove123 : CheckedMaskMove where
  level := 5
  source := 543095
  destination := 7101
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove124 : CheckedMaskMove where
  level := 5
  source := 544119
  destination := 39671
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove125 : CheckedMaskMove where
  level := 5
  source := 657783
  destination := 43823
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove126 : CheckedMaskMove where
  level := 5
  source := 658807
  destination := 43887
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove127 : CheckedMaskMove where
  level := 5
  source := 674167
  destination := 43895
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove128 : CheckedMaskMove where
  level := 5
  source := 675191
  destination := 44015
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove129 : CheckedMaskMove where
  level := 5
  source := 1050999
  destination := 41955
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove130 : CheckedMaskMove where
  level := 5
  source := 1052023
  destination := 41959
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove131 : CheckedMaskMove where
  level := 5
  source := 1067383
  destination := 42223
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove132 : CheckedMaskMove where
  level := 5
  source := 1068407
  destination := 44007
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove133 : CheckedMaskMove where
  level := 5
  source := 1182071
  destination := 44009
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove134 : CheckedMaskMove where
  level := 5
  source := 1183095
  destination := 44011
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove135 : CheckedMaskMove where
  level := 5
  source := 1198455
  destination := 44463
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove136 : CheckedMaskMove where
  level := 5
  source := 1199479
  destination := 44527
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove137 : CheckedMaskMove where
  level := 5
  source := 1575287
  destination := 44343
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove138 : CheckedMaskMove where
  level := 5
  source := 1576311
  destination := 44471
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove139 : CheckedMaskMove where
  level := 5
  source := 1591671
  destination := 44407
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove140 : CheckedMaskMove where
  level := 5
  source := 1592695
  destination := 44535
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove141 : CheckedMaskMove where
  level := 5
  source := 1706359
  destination := 44537
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove142 : CheckedMaskMove where
  level := 5
  source := 1707383
  destination := 44539
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove143 : CheckedMaskMove where
  level := 5
  source := 1722743
  destination := 44541
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove144 : CheckedMaskMove where
  level := 5
  source := 1723767
  destination := 44543
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨694, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-913667) 67108864, #[(⟨6, 694, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39524, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05207, maskMove0), (EN.Certificate.SharedKeys.v21799, maskMove1), (EN.Certificate.SharedKeys.v24172, maskMove2), (EN.Certificate.SharedKeys.v22180, maskMove3), (EN.Certificate.SharedKeys.v24235, maskMove4), (EN.Certificate.SharedKeys.v24501, maskMove5), (EN.Certificate.SharedKeys.v24750, maskMove6), (EN.Certificate.SharedKeys.v25780, maskMove7), (EN.Certificate.SharedKeys.v26457, maskMove8), (EN.Certificate.SharedKeys.v25978, maskMove9), (EN.Certificate.SharedKeys.v26541, maskMove10), (EN.Certificate.SharedKeys.v26103, maskMove11), (EN.Certificate.SharedKeys.v26651, maskMove12), (EN.Certificate.SharedKeys.v28100, maskMove13), (EN.Certificate.SharedKeys.v28134, maskMove14), (EN.Certificate.SharedKeys.v28189, maskMove15), (EN.Certificate.SharedKeys.v28255, maskMove16), (EN.Certificate.SharedKeys.v27410, maskMove17), (EN.Certificate.SharedKeys.v27440, maskMove18), (EN.Certificate.SharedKeys.v28279, maskMove19), (EN.Certificate.SharedKeys.v28310, maskMove20), (EN.Certificate.SharedKeys.v27489, maskMove21), (EN.Certificate.SharedKeys.v27753, maskMove22), (EN.Certificate.SharedKeys.v28366, maskMove23), (EN.Certificate.SharedKeys.v28432, maskMove24), (EN.Certificate.SharedKeys.v28477, maskMove25), (EN.Certificate.SharedKeys.v28532, maskMove26), (EN.Certificate.SharedKeys.v28587, maskMove27), (EN.Certificate.SharedKeys.v28653, maskMove28), (EN.Certificate.SharedKeys.v28708, maskMove29), (EN.Certificate.SharedKeys.v28774, maskMove30), (EN.Certificate.SharedKeys.v28840, maskMove31), (EN.Certificate.SharedKeys.v28918, maskMove32)]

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
  replayPatternAt 2 ⟨31, (0, 2), (0, 2), #[1, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-3933949) 67108864, #[(⟨4, 31, 1, 1, #[1, 0, 1, 0]⟩, 1), (⟨4, 31, 1, 1, #[2, 0, 1, 0]⟩, -1), (⟨5, 63, 1, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 2, 2, #[1, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00607, maskMove33), (EN.Certificate.SharedKeys.v01538, maskMove34), (EN.Certificate.SharedKeys.v01788, maskMove35), (EN.Certificate.SharedKeys.v02804, maskMove36), (EN.Certificate.SharedKeys.v03353, maskMove37), (EN.Certificate.SharedKeys.v02941, maskMove38), (EN.Certificate.SharedKeys.v03476, maskMove39), (EN.Certificate.SharedKeys.v03534, maskMove40), (EN.Certificate.SharedKeys.v03715, maskMove41)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 2), #[1, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-3565535) 67108864, #[(⟨4, 31, 1, 1, #[1, 0, 1, 0]⟩, 1), (⟨4, 31, 1, 1, #[1, 0, 2, 0]⟩, -1), (⟨5, 187, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 4, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 495, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 495, 5, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 2, #[1, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00600, maskMove33), (EN.Certificate.SharedKeys.v02047, maskMove42), (EN.Certificate.SharedKeys.v02804, maskMove36), (EN.Certificate.SharedKeys.v03029, maskMove43), (EN.Certificate.SharedKeys.v03353, maskMove37), (EN.Certificate.SharedKeys.v03107, maskMove44), (EN.Certificate.SharedKeys.v03534, maskMove40), (EN.Certificate.SharedKeys.v03611, maskMove45), (EN.Certificate.SharedKeys.v03715, maskMove41)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 2), #[1, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-156041) 4194304, #[(⟨4, 31, 1, 1, #[1, 0, 1, 0]⟩, 1), (⟨4, 31, 1, 1, #[1, 1, 1, 0]⟩, -1), (⟨5, 63, 4, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 4, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 255, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 2, #[1, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00603, maskMove33), (EN.Certificate.SharedKeys.v01670, maskMove46), (EN.Certificate.SharedKeys.v01788, maskMove35), (EN.Certificate.SharedKeys.v03029, maskMove43), (EN.Certificate.SharedKeys.v03353, maskMove37), (EN.Certificate.SharedKeys.v03066, maskMove47), (EN.Certificate.SharedKeys.v03476, maskMove39), (EN.Certificate.SharedKeys.v03611, maskMove45), (EN.Certificate.SharedKeys.v03715, maskMove41)]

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
  replayPatternAt 2 ⟨31, (0, 2), (0, 2), #[1, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-1672185) 33554432, #[(⟨4, 31, 1, 1, #[1, 0, 1, 0]⟩, 1), (⟨4, 31, 1, 1, #[1, 0, 1, 1]⟩, -1), (⟨5, 187, 5, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 223, 2, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 495, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 255, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 2, #[1, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00599, maskMove33), (EN.Certificate.SharedKeys.v02251, maskMove48), (EN.Certificate.SharedKeys.v02941, maskMove38), (EN.Certificate.SharedKeys.v03066, maskMove47), (EN.Certificate.SharedKeys.v03476, maskMove39), (EN.Certificate.SharedKeys.v03107, maskMove44), (EN.Certificate.SharedKeys.v03534, maskMove40), (EN.Certificate.SharedKeys.v03611, maskMove45), (EN.Certificate.SharedKeys.v03715, maskMove41)]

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
  replayPatternAt 3 ⟨187, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (1374109) 67108864, #[(⟨5, 187, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02042, maskMove49), (EN.Certificate.SharedKeys.v05219, maskMove50), (EN.Certificate.SharedKeys.v06408, maskMove51), (EN.Certificate.SharedKeys.v07502, maskMove52), (EN.Certificate.SharedKeys.v08913, maskMove53), (EN.Certificate.SharedKeys.v08661, maskMove54), (EN.Certificate.SharedKeys.v09182, maskMove55), (EN.Certificate.SharedKeys.v12023, maskMove56), (EN.Certificate.SharedKeys.v12141, maskMove57), (EN.Certificate.SharedKeys.v09861, maskMove58), (EN.Certificate.SharedKeys.v12649, maskMove59), (EN.Certificate.SharedKeys.v11001, maskMove60), (EN.Certificate.SharedKeys.v13419, maskMove61), (EN.Certificate.SharedKeys.v13462, maskMove62), (EN.Certificate.SharedKeys.v13665, maskMove63), (EN.Certificate.SharedKeys.v13969, maskMove64), (EN.Certificate.SharedKeys.v14245, maskMove65)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-102725) 16777216, #[(⟨5, 187, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02047, maskMove49), (EN.Certificate.SharedKeys.v04564, maskMove66), (EN.Certificate.SharedKeys.v06408, maskMove51), (EN.Certificate.SharedKeys.v06463, maskMove67), (EN.Certificate.SharedKeys.v08913, maskMove53), (EN.Certificate.SharedKeys.v06659, maskMove68), (EN.Certificate.SharedKeys.v09182, maskMove55), (EN.Certificate.SharedKeys.v09220, maskMove69), (EN.Certificate.SharedKeys.v12141, maskMove57), (EN.Certificate.SharedKeys.v12376, maskMove70), (EN.Certificate.SharedKeys.v12649, maskMove59), (EN.Certificate.SharedKeys.v12674, maskMove71), (EN.Certificate.SharedKeys.v13419, maskMove61), (EN.Certificate.SharedKeys.v12877, maskMove72), (EN.Certificate.SharedKeys.v13665, maskMove63), (EN.Certificate.SharedKeys.v13724, maskMove73), (EN.Certificate.SharedKeys.v14245, maskMove65)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-40671) 33554432, #[(⟨5, 187, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 0, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 695, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02041, maskMove49), (EN.Certificate.SharedKeys.v05371, maskMove74), (EN.Certificate.SharedKeys.v06463, maskMove67), (EN.Certificate.SharedKeys.v07502, maskMove52), (EN.Certificate.SharedKeys.v08913, maskMove53), (EN.Certificate.SharedKeys.v08715, maskMove75), (EN.Certificate.SharedKeys.v09220, maskMove69), (EN.Certificate.SharedKeys.v12023, maskMove56), (EN.Certificate.SharedKeys.v12141, maskMove57), (EN.Certificate.SharedKeys.v09986, maskMove76), (EN.Certificate.SharedKeys.v12674, maskMove71), (EN.Certificate.SharedKeys.v11001, maskMove60), (EN.Certificate.SharedKeys.v13419, maskMove61), (EN.Certificate.SharedKeys.v13521, maskMove77), (EN.Certificate.SharedKeys.v13724, maskMove73), (EN.Certificate.SharedKeys.v13969, maskMove64), (EN.Certificate.SharedKeys.v14245, maskMove65)]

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
  replayPatternAt 3 ⟨187, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-214905) 33554432, #[(⟨5, 187, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 0, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 758, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02040, maskMove49), (EN.Certificate.SharedKeys.v05825, maskMove78), (EN.Certificate.SharedKeys.v06659, maskMove68), (EN.Certificate.SharedKeys.v08661, maskMove54), (EN.Certificate.SharedKeys.v09182, maskMove55), (EN.Certificate.SharedKeys.v08715, maskMove75), (EN.Certificate.SharedKeys.v09220, maskMove69), (EN.Certificate.SharedKeys.v12023, maskMove56), (EN.Certificate.SharedKeys.v12141, maskMove57), (EN.Certificate.SharedKeys.v12749, maskMove79), (EN.Certificate.SharedKeys.v12877, maskMove72), (EN.Certificate.SharedKeys.v13462, maskMove62), (EN.Certificate.SharedKeys.v13665, maskMove63), (EN.Certificate.SharedKeys.v13521, maskMove77), (EN.Certificate.SharedKeys.v13724, maskMove73), (EN.Certificate.SharedKeys.v13969, maskMove64), (EN.Certificate.SharedKeys.v14245, maskMove65)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-585953) 16777216, #[(⟨5, 187, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 1780, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02039, maskMove49), (EN.Certificate.SharedKeys.v08621, maskMove80), (EN.Certificate.SharedKeys.v12376, maskMove70), (EN.Certificate.SharedKeys.v09861, maskMove58), (EN.Certificate.SharedKeys.v12649, maskMove59), (EN.Certificate.SharedKeys.v09986, maskMove76), (EN.Certificate.SharedKeys.v12674, maskMove71), (EN.Certificate.SharedKeys.v11001, maskMove60), (EN.Certificate.SharedKeys.v13419, maskMove61), (EN.Certificate.SharedKeys.v12749, maskMove79), (EN.Certificate.SharedKeys.v12877, maskMove72), (EN.Certificate.SharedKeys.v13462, maskMove62), (EN.Certificate.SharedKeys.v13665, maskMove63), (EN.Certificate.SharedKeys.v13521, maskMove77), (EN.Certificate.SharedKeys.v13724, maskMove73), (EN.Certificate.SharedKeys.v13969, maskMove64), (EN.Certificate.SharedKeys.v14245, maskMove65)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-272405) 16777216, #[(⟨5, 63, 1, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 63, 1, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 127, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1759, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1791, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 927, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01538, maskMove34), (EN.Certificate.SharedKeys.v04153, maskMove81), (EN.Certificate.SharedKeys.v04397, maskMove82), (EN.Certificate.SharedKeys.v05691, maskMove83), (EN.Certificate.SharedKeys.v06859, maskMove84), (EN.Certificate.SharedKeys.v05743, maskMove85), (EN.Certificate.SharedKeys.v06912, maskMove86), (EN.Certificate.SharedKeys.v08482, maskMove87), (EN.Certificate.SharedKeys.v09405, maskMove88), (EN.Certificate.SharedKeys.v07358, maskMove89), (EN.Certificate.SharedKeys.v07983, maskMove90), (EN.Certificate.SharedKeys.v10114, maskMove91), (EN.Certificate.SharedKeys.v10796, maskMove92), (EN.Certificate.SharedKeys.v10140, maskMove93), (EN.Certificate.SharedKeys.v10827, maskMove94), (EN.Certificate.SharedKeys.v11343, maskMove95), (EN.Certificate.SharedKeys.v11683, maskMove96)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-223673) 67108864, #[(⟨5, 63, 1, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 63, 1, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 695, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2046, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01529, maskMove34), (EN.Certificate.SharedKeys.v05218, maskMove97), (EN.Certificate.SharedKeys.v05691, maskMove83), (EN.Certificate.SharedKeys.v06463, maskMove98), (EN.Certificate.SharedKeys.v06859, maskMove84), (EN.Certificate.SharedKeys.v08342, maskMove99), (EN.Certificate.SharedKeys.v08482, maskMove87), (EN.Certificate.SharedKeys.v09220, maskMove100), (EN.Certificate.SharedKeys.v09405, maskMove88), (EN.Certificate.SharedKeys.v09858, maskMove101), (EN.Certificate.SharedKeys.v10114, maskMove91), (EN.Certificate.SharedKeys.v10477, maskMove102), (EN.Certificate.SharedKeys.v10796, maskMove92), (EN.Certificate.SharedKeys.v11118, maskMove103), (EN.Certificate.SharedKeys.v11343, maskMove95), (EN.Certificate.SharedKeys.v11528, maskMove104), (EN.Certificate.SharedKeys.v11683, maskMove96)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (149939) 16777216, #[(⟨5, 63, 1, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 63, 1, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 247, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 959, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01533, maskMove34), (EN.Certificate.SharedKeys.v04276, maskMove105), (EN.Certificate.SharedKeys.v04397, maskMove82), (EN.Certificate.SharedKeys.v06463, maskMove98), (EN.Certificate.SharedKeys.v06859, maskMove84), (EN.Certificate.SharedKeys.v06510, maskMove106), (EN.Certificate.SharedKeys.v06912, maskMove86), (EN.Certificate.SharedKeys.v09220, maskMove100), (EN.Certificate.SharedKeys.v09405, maskMove88), (EN.Certificate.SharedKeys.v07680, maskMove107), (EN.Certificate.SharedKeys.v07983, maskMove90), (EN.Certificate.SharedKeys.v10477, maskMove102), (EN.Certificate.SharedKeys.v10796, maskMove92), (EN.Certificate.SharedKeys.v10580, maskMove108), (EN.Certificate.SharedKeys.v10827, maskMove94), (EN.Certificate.SharedKeys.v11528, maskMove104), (EN.Certificate.SharedKeys.v11683, maskMove96)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-554751) 67108864, #[(⟨5, 63, 1, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 63, 1, 1, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 695, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01528, maskMove34), (EN.Certificate.SharedKeys.v05307, maskMove109), (EN.Certificate.SharedKeys.v05743, maskMove85), (EN.Certificate.SharedKeys.v06510, maskMove106), (EN.Certificate.SharedKeys.v06912, maskMove86), (EN.Certificate.SharedKeys.v08342, maskMove99), (EN.Certificate.SharedKeys.v08482, maskMove87), (EN.Certificate.SharedKeys.v09220, maskMove100), (EN.Certificate.SharedKeys.v09405, maskMove88), (EN.Certificate.SharedKeys.v09947, maskMove110), (EN.Certificate.SharedKeys.v10140, maskMove93), (EN.Certificate.SharedKeys.v10580, maskMove108), (EN.Certificate.SharedKeys.v10827, maskMove94), (EN.Certificate.SharedKeys.v11118, maskMove103), (EN.Certificate.SharedKeys.v11343, maskMove95), (EN.Certificate.SharedKeys.v11528, maskMove104), (EN.Certificate.SharedKeys.v11683, maskMove96)]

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
  replayPatternAt 3 ⟨63, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (664409) 67108864, #[(⟨5, 63, 1, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 63, 1, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 923, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 927, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 959, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01527, maskMove34), (EN.Certificate.SharedKeys.v07157, maskMove111), (EN.Certificate.SharedKeys.v07358, maskMove89), (EN.Certificate.SharedKeys.v07680, maskMove107), (EN.Certificate.SharedKeys.v07983, maskMove90), (EN.Certificate.SharedKeys.v09858, maskMove101), (EN.Certificate.SharedKeys.v10114, maskMove91), (EN.Certificate.SharedKeys.v10477, maskMove102), (EN.Certificate.SharedKeys.v10796, maskMove92), (EN.Certificate.SharedKeys.v09947, maskMove110), (EN.Certificate.SharedKeys.v10140, maskMove93), (EN.Certificate.SharedKeys.v10580, maskMove108), (EN.Certificate.SharedKeys.v10827, maskMove94), (EN.Certificate.SharedKeys.v11118, maskMove103), (EN.Certificate.SharedKeys.v11343, maskMove95), (EN.Certificate.SharedKeys.v11528, maskMove104), (EN.Certificate.SharedKeys.v11683, maskMove96)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-162221) 33554432, #[(⟨6, 695, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05219, maskMove112), (EN.Certificate.SharedKeys.v16304, maskMove113), (EN.Certificate.SharedKeys.v16969, maskMove114), (EN.Certificate.SharedKeys.v17087, maskMove115), (EN.Certificate.SharedKeys.v18557, maskMove116), (EN.Certificate.SharedKeys.v18155, maskMove117), (EN.Certificate.SharedKeys.v18886, maskMove118), (EN.Certificate.SharedKeys.v21989, maskMove119), (EN.Certificate.SharedKeys.v22612, maskMove120), (EN.Certificate.SharedKeys.v18307, maskMove121), (EN.Certificate.SharedKeys.v22281, maskMove122), (EN.Certificate.SharedKeys.v19232, maskMove123), (EN.Certificate.SharedKeys.v22851, maskMove124), (EN.Certificate.SharedKeys.v25695, maskMove125), (EN.Certificate.SharedKeys.v25920, maskMove126), (EN.Certificate.SharedKeys.v26237, maskMove127), (EN.Certificate.SharedKeys.v26917, maskMove128), (EN.Certificate.SharedKeys.v24175, maskMove129), (EN.Certificate.SharedKeys.v24237, maskMove130), (EN.Certificate.SharedKeys.v24811, maskMove131), (EN.Certificate.SharedKeys.v26459, maskMove132), (EN.Certificate.SharedKeys.v26542, maskMove133), (EN.Certificate.SharedKeys.v26652, maskMove134), (EN.Certificate.SharedKeys.v28201, maskMove135), (EN.Certificate.SharedKeys.v28965, maskMove136), (EN.Certificate.SharedKeys.v27574, maskMove137), (EN.Certificate.SharedKeys.v28388, maskMove138), (EN.Certificate.SharedKeys.v27889, maskMove139), (EN.Certificate.SharedKeys.v29057, maskMove140), (EN.Certificate.SharedKeys.v29175, maskMove141), (EN.Certificate.SharedKeys.v29319, maskMove142), (EN.Certificate.SharedKeys.v29463, maskMove143), (EN.Certificate.SharedKeys.v29632, maskMove144)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05232
end
