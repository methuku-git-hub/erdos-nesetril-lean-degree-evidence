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
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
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
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows04944

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def maskMove0 : CheckedMaskMove where
  level := 4
  source := 694
  destination := 694
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove1 : CheckedMaskMove where
  level := 5
  source := 18774
  destination := 2859
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove2 : CheckedMaskMove where
  level := 5
  source := 18806
  destination := 2937
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove3 : CheckedMaskMove where
  level := 5
  source := 19798
  destination := 6890
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove4 : CheckedMaskMove where
  level := 5
  source := 19830
  destination := 6894
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove5 : CheckedMaskMove where
  level := 5
  source := 149846
  destination := 39526
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove6 : CheckedMaskMove where
  level := 5
  source := 149878
  destination := 39534
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove7 : CheckedMaskMove where
  level := 5
  source := 150870
  destination := 39658
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove8 : CheckedMaskMove where
  level := 5
  source := 150902
  destination := 39662
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove9 : CheckedMaskMove where
  level := 5
  source := 543062
  destination := 7089
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove10 : CheckedMaskMove where
  level := 5
  source := 543094
  destination := 7093
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove11 : CheckedMaskMove where
  level := 5
  source := 544086
  destination := 39665
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove12 : CheckedMaskMove where
  level := 5
  source := 544118
  destination := 39667
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove13 : CheckedMaskMove where
  level := 5
  source := 674134
  destination := 43889
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove14 : CheckedMaskMove where
  level := 5
  source := 674166
  destination := 43891
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove15 : CheckedMaskMove where
  level := 5
  source := 675158
  destination := 44012
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove16 : CheckedMaskMove where
  level := 5
  source := 675190
  destination := 44013
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1067350
  destination := 42101
  witness := ⟨#[1, 3, 0, 6, 4, 2, 5], #[2, 0, 5, 1, 4, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1067382
  destination := 42221
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1068374
  destination := 43878
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1068406
  destination := 44006
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1198422
  destination := 44460
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1198454
  destination := 44461
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1199446
  destination := 44462
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1199478
  destination := 44463
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1591638
  destination := 44341
  witness := ⟨#[1, 5, 0, 6, 2, 4, 3], #[2, 0, 4, 6, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1591670
  destination := 44403
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1592662
  destination := 44470
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1592694
  destination := 44471
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1722710
  destination := 44476
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1722742
  destination := 44477
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1723734
  destination := 44478
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1723766
  destination := 44479
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove33 : CheckedMaskMove where
  level := 5
  source := 133462
  destination := 6821
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove34 : CheckedMaskMove where
  level := 5
  source := 133494
  destination := 6830
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove35 : CheckedMaskMove where
  level := 5
  source := 134486
  destination := 6892
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove36 : CheckedMaskMove where
  level := 5
  source := 134518
  destination := 7086
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove37 : CheckedMaskMove where
  level := 5
  source := 657750
  destination := 43814
  witness := ⟨#[0, 5, 2, 3, 1, 6, 4], #[0, 4, 2, 3, 6, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove38 : CheckedMaskMove where
  level := 5
  source := 657782
  destination := 43821
  witness := ⟨#[0, 5, 1, 4, 2, 6, 3], #[0, 2, 4, 6, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove39 : CheckedMaskMove where
  level := 5
  source := 658774
  destination := 43884
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove40 : CheckedMaskMove where
  level := 5
  source := 658806
  destination := 43885
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1182038
  destination := 43888
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1182070
  destination := 44008
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1183062
  destination := 43892
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1183094
  destination := 44010
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1706326
  destination := 44472
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1706358
  destination := 44473
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1707350
  destination := 44474
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1707382
  destination := 44475
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove49 : CheckedMaskMove where
  level := 5
  source := 526678
  destination := 6826
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove50 : CheckedMaskMove where
  level := 5
  source := 526710
  destination := 6841
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove51 : CheckedMaskMove where
  level := 5
  source := 527702
  destination := 39537
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove52 : CheckedMaskMove where
  level := 5
  source := 527734
  destination := 39541
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1575254
  destination := 44337
  witness := ⟨#[1, 5, 0, 6, 2, 4, 3], #[2, 0, 4, 6, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1575286
  destination := 44339
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1576278
  destination := 44466
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1576310
  destination := 44467
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1050966
  destination := 39524
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1050998
  destination := 41954
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1051990
  destination := 39540
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1052022
  destination := 41958
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove61 : CheckedMaskMove where
  level := 3
  source := 185
  destination := 185
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove62 : CheckedMaskMove where
  level := 4
  source := 2665
  destination := 694
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove63 : CheckedMaskMove where
  level := 4
  source := 2681
  destination := 762
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove64 : CheckedMaskMove where
  level := 4
  source := 2921
  destination := 923
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove65 : CheckedMaskMove where
  level := 4
  source := 2937
  destination := 1781
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove66 : CheckedMaskMove where
  level := 4
  source := 10857
  destination := 1780
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove67 : CheckedMaskMove where
  level := 4
  source := 10873
  destination := 1788
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove68 : CheckedMaskMove where
  level := 4
  source := 11113
  destination := 5873
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove69 : CheckedMaskMove where
  level := 4
  source := 11129
  destination := 5875
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove70 : CheckedMaskMove where
  level := 4
  source := 19049
  destination := 1881
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove71 : CheckedMaskMove where
  level := 4
  source := 19065
  destination := 5941
  witness := ⟨#[2, 1, 0, 5, 4, 3], #[2, 1, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove72 : CheckedMaskMove where
  level := 4
  source := 19305
  destination := 1885
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove73 : CheckedMaskMove where
  level := 4
  source := 19321
  destination := 5943
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove74 : CheckedMaskMove where
  level := 4
  source := 27241
  destination := 5948
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove75 : CheckedMaskMove where
  level := 4
  source := 27257
  destination := 5949
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove76 : CheckedMaskMove where
  level := 4
  source := 27497
  destination := 5950
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove77 : CheckedMaskMove where
  level := 4
  source := 27513
  destination := 5951
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove78 : CheckedMaskMove where
  level := 4
  source := 633
  destination := 633
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove79 : CheckedMaskMove where
  level := 4
  source := 889
  destination := 761
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove80 : CheckedMaskMove where
  level := 4
  source := 8825
  destination := 762
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove81 : CheckedMaskMove where
  level := 4
  source := 9081
  destination := 1781
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove82 : CheckedMaskMove where
  level := 4
  source := 17017
  destination := 5907
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove83 : CheckedMaskMove where
  level := 4
  source := 17273
  destination := 5911
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove84 : CheckedMaskMove where
  level := 4
  source := 25209
  destination := 5941
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove85 : CheckedMaskMove where
  level := 4
  source := 25465
  destination := 5943
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove86 : CheckedMaskMove where
  level := 4
  source := 873
  destination := 663
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove87 : CheckedMaskMove where
  level := 4
  source := 9065
  destination := 923
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove88 : CheckedMaskMove where
  level := 4
  source := 17257
  destination := 926
  witness := ⟨#[4, 0, 2, 3, 1, 5], #[1, 4, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove89 : CheckedMaskMove where
  level := 4
  source := 25449
  destination := 1885
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove90 : CheckedMaskMove where
  level := 4
  source := 8809
  destination := 694
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove91 : CheckedMaskMove where
  level := 4
  source := 25193
  destination := 1881
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove92 : CheckedMaskMove where
  level := 4
  source := 17001
  destination := 760
  witness := ⟨#[4, 1, 2, 3, 0, 5], #[4, 1, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove93 : CheckedMaskMove where
  level := 5
  source := 2422
  destination := 2422
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove94 : CheckedMaskMove where
  level := 5
  source := 3446
  destination := 2926
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove95 : CheckedMaskMove where
  level := 5
  source := 3414
  destination := 2546
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove96 : CheckedMaskMove where
  level := 1
  source := 7
  destination := 7
  witness := ⟨#[0, 1, 2], #[0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove97 : CheckedMaskMove where
  level := 2
  source := 43
  destination := 15
  witness := ⟨#[1, 2, 0, 3], #[2, 0, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove98 : CheckedMaskMove where
  level := 2
  source := 47
  destination := 31
  witness := ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove99 : CheckedMaskMove where
  level := 2
  source := 59
  destination := 31
  witness := ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove100 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def keys0 : List PatternKey := [⟨3, 7, 0, 1, #[1, 0, 2]⟩]

theorem keysOK0 : sharedTargetsWithActionsOK (7 : ActiveMask 1) ReplayCompact.Counts3.actions3 keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, sharedTargetsWithActionsOK_sound (7 : ActiveMask 1)
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) ReplayCompact.Counts3.actions3 ReplayCompact.Counts3.actionsOK3 _ keysOK0⟩

def keys1 : List PatternKey := [⟨4, 15, 0, 3, #[1, 1, 0, 0]⟩]

theorem keysOK1 : keys1.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size4.keys15.contains k) = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK1 k hk))⟩

def keys2 : List PatternKey := [⟨4, 31, 0, 1, #[1, 1, 0, 0]⟩, ⟨4, 31, 1, 3, #[0, 1, 1, 0]⟩]

theorem keysOK2 : keys2.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size4.keys31.contains k) = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys31_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK2 k hk))⟩

def keys3 : List PatternKey := [⟨4, 63, 0, 1, #[1, 0, 1, 0]⟩]

theorem keysOK3 : keys3.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size4.keys63.contains k) = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys63_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK3 k hk))⟩

def keys4 : List PatternKey := [⟨5, 185, 3, 4, #[0, 0, 1, 0, 1]⟩, ⟨5, 185, 3, 4, #[0, 0, 1, 1, 0]⟩, ⟨5, 185, 3, 4, #[0, 0, 2, 0, 0]⟩, ⟨5, 185, 3, 4, #[0, 1, 1, 0, 0]⟩, ⟨5, 185, 3, 4, #[1, 0, 1, 0, 0]⟩]

theorem keysOK4 : keys4.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys185.contains k) = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK4 k hk))⟩

def keys5 : List PatternKey := [⟨6, 633, 3, 5, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK5 : keys5.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys633.contains k) = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK5 k hk))⟩

def keys6 : List PatternKey := [⟨6, 663, 1, 7, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK6 : keys6.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys663.contains k) = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK6 k hk))⟩

def keys7 : List PatternKey := [⟨6, 694, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 694, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 694, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 694, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 694, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 694, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 694, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 694, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 694, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 694, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 694, 7, 9, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK7 : keys7.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys694.contains k) = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK7 k hk))⟩

def keys8 : List PatternKey := [⟨6, 760, 3, 5, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK8 : keys8.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys760.contains k) = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK8 k hk))⟩

def keys9 : List PatternKey := [⟨6, 761, 4, 5, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK9 : keys9.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys761.contains k) = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK9 k hk))⟩

def keys10 : List PatternKey := [⟨6, 762, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 762, 4, 9, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK10 : keys10.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys762.contains k) = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK10 k hk))⟩

def keys11 : List PatternKey := [⟨6, 923, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 923, 3, 9, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK11 : keys11.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys923.contains k) = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK11 k hk))⟩

def keys12 : List PatternKey := [⟨6, 926, 1, 7, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK12 : keys12.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys926.contains k) = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK12 k hk))⟩

def keys13 : List PatternKey := [⟨6, 1780, 4, 6, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK13 : keys13.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1780.contains k) = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK13 k hk))⟩

def keys14 : List PatternKey := [⟨6, 1781, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 1781, 4, 7, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK14 : keys14.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1781.contains k) = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK14 k hk))⟩

def keys15 : List PatternKey := [⟨6, 1788, 4, 6, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK15 : keys15.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1788.contains k) = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK15 k hk))⟩

def keys16 : List PatternKey := [⟨6, 1881, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 1881, 4, 10, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK16 : keys16.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1881.contains k) = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK16 k hk))⟩

def keys17 : List PatternKey := [⟨6, 1885, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 1885, 4, 10, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK17 : keys17.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1885.contains k) = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK17 k hk))⟩

def keys18 : List PatternKey := [⟨6, 5873, 4, 5, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsWithActionsOK (5873 : ActiveMask 4) ReplayCompact.Counts6.actions120 keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsWithActionsOK_sound (5873 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions120 ReplayCompact.Counts6.actionsOK120 _ keysOK18⟩

def keys19 : List PatternKey := [⟨6, 5875, 4, 6, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK19 : sharedTargetsWithActionsOK (5875 : ActiveMask 4) ReplayCompact.Counts6.actions121 keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsWithActionsOK_sound (5875 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions121 ReplayCompact.Counts6.actionsOK121 _ keysOK19⟩

def keys20 : List PatternKey := [⟨6, 5907, 0, 9, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK20 : sharedTargetsWithActionsOK (5907 : ActiveMask 4) ReplayCompact.Counts6.actions125 keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsWithActionsOK_sound (5907 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions125 ReplayCompact.Counts6.actionsOK125 _ keysOK20⟩

def keys21 : List PatternKey := [⟨6, 5911, 0, 10, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsWithActionsOK (5911 : ActiveMask 4) ReplayCompact.Counts6.actions126 keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsWithActionsOK_sound (5911 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions126 ReplayCompact.Counts6.actionsOK126 _ keysOK21⟩

def keys22 : List PatternKey := [⟨6, 5941, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5941, 4, 12, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK22 : sharedTargetsWithActionsOK (5941 : ActiveMask 4) ReplayCompact.Counts6.actions128 keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsWithActionsOK_sound (5941 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions128 ReplayCompact.Counts6.actionsOK128 _ keysOK22⟩

def keys23 : List PatternKey := [⟨6, 5943, 0, 12, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5943, 4, 12, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK23 : sharedTargetsWithActionsOK (5943 : ActiveMask 4) ReplayCompact.Counts6.actions129 keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsWithActionsOK_sound (5943 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions129 ReplayCompact.Counts6.actionsOK129 _ keysOK23⟩

def keys24 : List PatternKey := [⟨6, 5948, 2, 8, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK24 : sharedTargetsWithActionsOK (5948 : ActiveMask 4) ReplayCompact.Counts6.actions130 keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsWithActionsOK_sound (5948 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions130 ReplayCompact.Counts6.actionsOK130 _ keysOK24⟩

def keys25 : List PatternKey := [⟨6, 5949, 8, 9, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK25 : sharedTargetsWithActionsOK (5949 : ActiveMask 4) ReplayCompact.Counts6.actions131 keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsWithActionsOK_sound (5949 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions131 ReplayCompact.Counts6.actionsOK131 _ keysOK25⟩

def keys26 : List PatternKey := [⟨6, 5950, 2, 8, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK26 : sharedTargetsWithActionsOK (5950 : ActiveMask 4) ReplayCompact.Counts6.actions132 keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsWithActionsOK_sound (5950 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions132 ReplayCompact.Counts6.actionsOK132 _ keysOK26⟩

def keys27 : List PatternKey := [⟨6, 5951, 8, 9, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK27 : sharedTargetsWithActionsOK (5951 : ActiveMask 4) ReplayCompact.Counts6.actions133 keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsWithActionsOK_sound (5951 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions133 ReplayCompact.Counts6.actionsOK133 _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 2422, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (2422 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (2422 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 2546, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (2546 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (2546 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 2859, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2859, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (2859 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (2859 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 2926, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (2926 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (2926 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 2937, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2937, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (2937 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (2937 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 6821, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6821, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (6821 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (6821 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 6826, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6826, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (6826 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (6826 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 6830, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6830, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (6830 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (6830 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 6841, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6841, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (6841 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (6841 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 6890, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6890, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (6890 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (6890 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 6892, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6892, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (6892 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (6892 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 6894, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6894, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (6894 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (6894 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 7086, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7086, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsOK_seven (7086 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsOK_seven_sound (7086 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 7089, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7089, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsOK_seven (7089 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsOK_seven_sound (7089 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 7093, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7093, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsOK_seven (7093 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsOK_seven_sound (7093 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 39524, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39524, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : sharedTargetsOK_seven (39524 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, sharedTargetsOK_seven_sound (39524 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 39526, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39526, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : sharedTargetsOK_seven (39526 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, sharedTargetsOK_seven_sound (39526 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 39534, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39534, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : sharedTargetsOK_seven (39534 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, sharedTargetsOK_seven_sound (39534 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 39537, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39537, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : sharedTargetsOK_seven (39537 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, sharedTargetsOK_seven_sound (39537 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def keys47 : List PatternKey := [⟨7, 39540, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39540, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK47 : sharedTargetsOK_seven (39540 : ActiveMask 5) keys47 = true := by
  decide +kernel

def targetPart47 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys47, sharedTargetsOK_seven_sound (39540 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK47⟩

def keys48 : List PatternKey := [⟨7, 39541, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39541, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK48 : sharedTargetsOK_seven (39541 : ActiveMask 5) keys48 = true := by
  decide +kernel

def targetPart48 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys48, sharedTargetsOK_seven_sound (39541 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK48⟩

def keys49 : List PatternKey := [⟨7, 39658, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39658, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK49 : sharedTargetsOK_seven (39658 : ActiveMask 5) keys49 = true := by
  decide +kernel

def targetPart49 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys49, sharedTargetsOK_seven_sound (39658 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK49⟩

def keys50 : List PatternKey := [⟨7, 39662, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39662, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK50 : sharedTargetsOK_seven (39662 : ActiveMask 5) keys50 = true := by
  decide +kernel

def targetPart50 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys50, sharedTargetsOK_seven_sound (39662 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK50⟩

def keys51 : List PatternKey := [⟨7, 39665, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39665, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK51 : sharedTargetsOK_seven (39665 : ActiveMask 5) keys51 = true := by
  decide +kernel

def targetPart51 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys51, sharedTargetsOK_seven_sound (39665 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK51⟩

def keys52 : List PatternKey := [⟨7, 39667, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39667, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK52 : sharedTargetsOK_seven (39667 : ActiveMask 5) keys52 = true := by
  decide +kernel

def targetPart52 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys52, sharedTargetsOK_seven_sound (39667 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK52⟩

def keys53 : List PatternKey := [⟨7, 41954, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41954, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK53 : sharedTargetsOK_seven (41954 : ActiveMask 5) keys53 = true := by
  decide +kernel

def targetPart53 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys53, sharedTargetsOK_seven_sound (41954 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK53⟩

def keys54 : List PatternKey := [⟨7, 41958, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41958, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK54 : sharedTargetsOK_seven (41958 : ActiveMask 5) keys54 = true := by
  decide +kernel

def targetPart54 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys54, sharedTargetsOK_seven_sound (41958 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK54⟩

def keys55 : List PatternKey := [⟨7, 42101, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42101, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK55 : sharedTargetsOK_seven (42101 : ActiveMask 5) keys55 = true := by
  decide +kernel

def targetPart55 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys55, sharedTargetsOK_seven_sound (42101 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK55⟩

def keys56 : List PatternKey := [⟨7, 42221, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42221, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK56 : sharedTargetsOK_seven (42221 : ActiveMask 5) keys56 = true := by
  decide +kernel

def targetPart56 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys56, sharedTargetsOK_seven_sound (42221 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK56⟩

def keys57 : List PatternKey := [⟨7, 43814, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43814, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK57 : sharedTargetsOK_seven (43814 : ActiveMask 5) keys57 = true := by
  decide +kernel

def targetPart57 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys57, sharedTargetsOK_seven_sound (43814 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK57⟩

def keys58 : List PatternKey := [⟨7, 43821, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43821, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK58 : sharedTargetsOK_seven (43821 : ActiveMask 5) keys58 = true := by
  decide +kernel

def targetPart58 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys58, sharedTargetsOK_seven_sound (43821 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK58⟩

def keys59 : List PatternKey := [⟨7, 43878, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43878, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK59 : sharedTargetsOK_seven (43878 : ActiveMask 5) keys59 = true := by
  decide +kernel

def targetPart59 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys59, sharedTargetsOK_seven_sound (43878 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK59⟩

def keys60 : List PatternKey := [⟨7, 43884, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43884, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK60 : sharedTargetsOK_seven (43884 : ActiveMask 5) keys60 = true := by
  decide +kernel

def targetPart60 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys60, sharedTargetsOK_seven_sound (43884 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK60⟩

def keys61 : List PatternKey := [⟨7, 43885, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43885, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK61 : sharedTargetsOK_seven (43885 : ActiveMask 5) keys61 = true := by
  decide +kernel

def targetPart61 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys61, sharedTargetsOK_seven_sound (43885 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK61⟩

def keys62 : List PatternKey := [⟨7, 43888, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43888, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK62 : sharedTargetsOK_seven (43888 : ActiveMask 5) keys62 = true := by
  decide +kernel

def targetPart62 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys62, sharedTargetsOK_seven_sound (43888 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK62⟩

def keys63 : List PatternKey := [⟨7, 43889, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43889, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK63 : sharedTargetsOK_seven (43889 : ActiveMask 5) keys63 = true := by
  decide +kernel

def targetPart63 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys63, sharedTargetsOK_seven_sound (43889 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK63⟩

def keys64 : List PatternKey := [⟨7, 43891, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43891, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK64 : sharedTargetsOK_seven (43891 : ActiveMask 5) keys64 = true := by
  decide +kernel

def targetPart64 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys64, sharedTargetsOK_seven_sound (43891 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK64⟩

def keys65 : List PatternKey := [⟨7, 43892, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43892, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK65 : sharedTargetsOK_seven (43892 : ActiveMask 5) keys65 = true := by
  decide +kernel

def targetPart65 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys65, sharedTargetsOK_seven_sound (43892 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK65⟩

def keys66 : List PatternKey := [⟨7, 44006, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44006, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK66 : sharedTargetsOK_seven (44006 : ActiveMask 5) keys66 = true := by
  decide +kernel

def targetPart66 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys66, sharedTargetsOK_seven_sound (44006 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK66⟩

def keys67 : List PatternKey := [⟨7, 44008, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44008, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK67 : sharedTargetsOK_seven (44008 : ActiveMask 5) keys67 = true := by
  decide +kernel

def targetPart67 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys67, sharedTargetsOK_seven_sound (44008 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK67⟩

def keys68 : List PatternKey := [⟨7, 44010, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44010, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK68 : sharedTargetsOK_seven (44010 : ActiveMask 5) keys68 = true := by
  decide +kernel

def targetPart68 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys68, sharedTargetsOK_seven_sound (44010 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK68⟩

def keys69 : List PatternKey := [⟨7, 44012, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44012, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK69 : sharedTargetsOK_seven (44012 : ActiveMask 5) keys69 = true := by
  decide +kernel

def targetPart69 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys69, sharedTargetsOK_seven_sound (44012 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK69⟩

def keys70 : List PatternKey := [⟨7, 44013, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44013, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK70 : sharedTargetsOK_seven (44013 : ActiveMask 5) keys70 = true := by
  decide +kernel

def targetPart70 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys70, sharedTargetsOK_seven_sound (44013 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK70⟩

def keys71 : List PatternKey := [⟨7, 44337, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44337, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK71 : sharedTargetsOK_seven (44337 : ActiveMask 5) keys71 = true := by
  decide +kernel

def targetPart71 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys71, sharedTargetsOK_seven_sound (44337 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK71⟩

def keys72 : List PatternKey := [⟨7, 44339, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44339, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK72 : sharedTargetsOK_seven (44339 : ActiveMask 5) keys72 = true := by
  decide +kernel

def targetPart72 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys72, sharedTargetsOK_seven_sound (44339 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK72⟩

def keys73 : List PatternKey := [⟨7, 44341, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44341, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK73 : sharedTargetsOK_seven (44341 : ActiveMask 5) keys73 = true := by
  decide +kernel

def targetPart73 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys73, sharedTargetsOK_seven_sound (44341 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK73⟩

def keys74 : List PatternKey := [⟨7, 44403, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44403, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK74 : sharedTargetsOK_seven (44403 : ActiveMask 5) keys74 = true := by
  decide +kernel

def targetPart74 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys74, sharedTargetsOK_seven_sound (44403 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK74⟩

def keys75 : List PatternKey := [⟨7, 44460, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44460, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK75 : sharedTargetsOK_seven (44460 : ActiveMask 5) keys75 = true := by
  decide +kernel

def targetPart75 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys75, sharedTargetsOK_seven_sound (44460 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK75⟩

def keys76 : List PatternKey := [⟨7, 44461, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44461, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK76 : sharedTargetsOK_seven (44461 : ActiveMask 5) keys76 = true := by
  decide +kernel

def targetPart76 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys76, sharedTargetsOK_seven_sound (44461 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK76⟩

def keys77 : List PatternKey := [⟨7, 44462, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44462, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK77 : sharedTargetsOK_seven (44462 : ActiveMask 5) keys77 = true := by
  decide +kernel

def targetPart77 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys77, sharedTargetsOK_seven_sound (44462 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK77⟩

def keys78 : List PatternKey := [⟨7, 44463, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44463, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK78 : sharedTargetsOK_seven (44463 : ActiveMask 5) keys78 = true := by
  decide +kernel

def targetPart78 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys78, sharedTargetsOK_seven_sound (44463 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK78⟩

def keys79 : List PatternKey := [⟨7, 44466, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44466, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK79 : sharedTargetsOK_seven (44466 : ActiveMask 5) keys79 = true := by
  decide +kernel

def targetPart79 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys79, sharedTargetsOK_seven_sound (44466 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK79⟩

def keys80 : List PatternKey := [⟨7, 44467, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44467, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK80 : sharedTargetsOK_seven (44467 : ActiveMask 5) keys80 = true := by
  decide +kernel

def targetPart80 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys80, sharedTargetsOK_seven_sound (44467 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK80⟩

def keys81 : List PatternKey := [⟨7, 44470, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44470, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK81 : sharedTargetsOK_seven (44470 : ActiveMask 5) keys81 = true := by
  decide +kernel

def targetPart81 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys81, sharedTargetsOK_seven_sound (44470 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK81⟩

def keys82 : List PatternKey := [⟨7, 44471, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44471, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK82 : sharedTargetsOK_seven (44471 : ActiveMask 5) keys82 = true := by
  decide +kernel

def targetPart82 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys82, sharedTargetsOK_seven_sound (44471 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK82⟩

def keys83 : List PatternKey := [⟨7, 44472, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44472, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK83 : sharedTargetsOK_seven (44472 : ActiveMask 5) keys83 = true := by
  decide +kernel

def targetPart83 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys83, sharedTargetsOK_seven_sound (44472 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK83⟩

def keys84 : List PatternKey := [⟨7, 44473, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44473, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK84 : sharedTargetsOK_seven (44473 : ActiveMask 5) keys84 = true := by
  decide +kernel

def targetPart84 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys84, sharedTargetsOK_seven_sound (44473 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK84⟩

def keys85 : List PatternKey := [⟨7, 44474, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44474, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK85 : sharedTargetsOK_seven (44474 : ActiveMask 5) keys85 = true := by
  decide +kernel

def targetPart85 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys85, sharedTargetsOK_seven_sound (44474 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK85⟩

def keys86 : List PatternKey := [⟨7, 44475, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44475, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK86 : sharedTargetsOK_seven (44475 : ActiveMask 5) keys86 = true := by
  decide +kernel

def targetPart86 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys86, sharedTargetsOK_seven_sound (44475 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK86⟩

def keys87 : List PatternKey := [⟨7, 44476, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44476, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK87 : sharedTargetsOK_seven (44476 : ActiveMask 5) keys87 = true := by
  decide +kernel

def targetPart87 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys87, sharedTargetsOK_seven_sound (44476 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK87⟩

def keys88 : List PatternKey := [⟨7, 44477, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44477, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK88 : sharedTargetsOK_seven (44477 : ActiveMask 5) keys88 = true := by
  decide +kernel

def targetPart88 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys88, sharedTargetsOK_seven_sound (44477 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK88⟩

def keys89 : List PatternKey := [⟨7, 44478, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44478, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK89 : sharedTargetsOK_seven (44478 : ActiveMask 5) keys89 = true := by
  decide +kernel

def targetPart89 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys89, sharedTargetsOK_seven_sound (44478 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK89⟩

def keys90 : List PatternKey := [⟨7, 44479, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK90 : sharedTargetsOK_seven (44479 : ActiveMask 5) keys90 = true := by
  decide +kernel

def targetPart90 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys90, sharedTargetsOK_seven_sound (44479 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK90⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨3, 7, 0, 1, #[1, 0, 2]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[0]? = some ⟨3, 7, 0, 1, #[1, 0, 2]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨4, 15, 0, 3, #[1, 1, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨4, 15, 0, 3, #[1, 1, 0, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨4, 31, 0, 1, #[1, 1, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨4, 31, 0, 1, #[1, 1, 0, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨4, 31, 1, 3, #[0, 1, 1, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨4, 31, 1, 3, #[0, 1, 1, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨4, 63, 0, 1, #[1, 0, 1, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨4, 63, 0, 1, #[1, 0, 1, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨5, 185, 3, 4, #[0, 0, 1, 0, 1]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨5, 185, 3, 4, #[0, 0, 1, 0, 1]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨5, 185, 3, 4, #[0, 0, 1, 1, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨5, 185, 3, 4, #[0, 0, 1, 1, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨5, 185, 3, 4, #[0, 0, 2, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[2]? = some ⟨5, 185, 3, 4, #[0, 0, 2, 0, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨5, 185, 3, 4, #[0, 1, 1, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[3]? = some ⟨5, 185, 3, 4, #[0, 1, 1, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨5, 185, 3, 4, #[1, 0, 1, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[4]? = some ⟨5, 185, 3, 4, #[1, 0, 1, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 633, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨6, 633, 3, 5, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 663, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨6, 663, 1, 7, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 694, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨6, 694, 1, 5, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 694, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨6, 694, 1, 5, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨6, 694, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨6, 694, 1, 5, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨6, 694, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[3]? = some ⟨6, 694, 1, 5, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨6, 694, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[4]? = some ⟨6, 694, 1, 7, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨6, 694, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[5]? = some ⟨6, 694, 1, 7, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨6, 694, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[6]? = some ⟨6, 694, 1, 7, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨6, 694, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[7]? = some ⟨6, 694, 1, 7, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨6, 694, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[8]? = some ⟨6, 694, 1, 7, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨6, 694, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[9]? = some ⟨6, 694, 1, 7, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨6, 694, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[10]? = some ⟨6, 694, 7, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨6, 760, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨6, 760, 3, 5, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨6, 761, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨6, 761, 4, 5, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨6, 762, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨6, 762, 4, 5, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨6, 762, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨6, 762, 4, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨6, 923, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨6, 923, 0, 9, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨6, 923, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨6, 923, 3, 9, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨6, 926, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨6, 926, 1, 7, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨6, 1780, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨6, 1780, 4, 6, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨6, 1781, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨6, 1781, 4, 5, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨6, 1781, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨6, 1781, 4, 7, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨6, 1788, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨6, 1788, 4, 6, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨6, 1881, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨6, 1881, 0, 9, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨6, 1881, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨6, 1881, 4, 10, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨6, 1885, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨6, 1885, 0, 10, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨6, 1885, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨6, 1885, 4, 10, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨6, 5873, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨6, 5873, 4, 5, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨6, 5875, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨6, 5875, 4, 6, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨6, 5907, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨6, 5907, 0, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨6, 5911, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨6, 5911, 0, 10, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨6, 5941, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨6, 5941, 0, 10, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨6, 5941, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨6, 5941, 4, 12, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨6, 5943, 0, 12, #[0, 1, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨6, 5943, 0, 12, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨6, 5943, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨6, 5943, 4, 12, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨6, 5948, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨6, 5948, 2, 8, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨6, 5949, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨6, 5949, 8, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨6, 5950, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨6, 5950, 2, 8, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨6, 5951, 8, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 2422, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 2422, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 2546, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 2546, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 2859, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 2859, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 2859, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[1]? = some ⟨7, 2859, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 2926, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 2926, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 2937, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 2937, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 2937, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[1]? = some ⟨7, 2937, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 6821, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 6821, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 6821, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[1]? = some ⟨7, 6821, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 6826, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 6826, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 6826, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[1]? = some ⟨7, 6826, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 6830, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 6830, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 6830, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[1]? = some ⟨7, 6830, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 6841, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 6841, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 6841, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[1]? = some ⟨7, 6841, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 6890, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 6890, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 6890, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[1]? = some ⟨7, 6890, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 6892, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 6892, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 6892, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[1]? = some ⟨7, 6892, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 6894, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 6894, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 6894, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[1]? = some ⟨7, 6894, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 7086, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[0]? = some ⟨7, 7086, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 7086, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[1]? = some ⟨7, 7086, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 7089, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[0]? = some ⟨7, 7089, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 7089, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[1]? = some ⟨7, 7089, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 7093, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[0]? = some ⟨7, 7093, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 7093, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[1]? = some ⟨7, 7093, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 39524, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[0]? = some ⟨7, 39524, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 39524, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[1]? = some ⟨7, 39524, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 39526, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[0]? = some ⟨7, 39526, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 39526, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[1]? = some ⟨7, 39526, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 39534, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[0]? = some ⟨7, 39534, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 39534, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[1]? = some ⟨7, 39534, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 39537, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[0]? = some ⟨7, 39537, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 39537, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[1]? = some ⟨7, 39537, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 39540, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[0]? = some ⟨7, 39540, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 39540, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[1]? = some ⟨7, 39540, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 39541, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[0]? = some ⟨7, 39541, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 39541, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[1]? = some ⟨7, 39541, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 39658, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[0]? = some ⟨7, 39658, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 39658, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[1]? = some ⟨7, 39658, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 39662, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[0]? = some ⟨7, 39662, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 39662, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[1]? = some ⟨7, 39662, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 39665, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[0]? = some ⟨7, 39665, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 39665, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[1]? = some ⟨7, 39665, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 39667, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[0]? = some ⟨7, 39667, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 39667, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[1]? = some ⟨7, 39667, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 41954, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[0]? = some ⟨7, 41954, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 41954, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[1]? = some ⟨7, 41954, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 41958, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[0]? = some ⟨7, 41958, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 41958, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[1]? = some ⟨7, 41958, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 42101, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[0]? = some ⟨7, 42101, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 42101, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[1]? = some ⟨7, 42101, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 42221, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[0]? = some ⟨7, 42221, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 42221, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[1]? = some ⟨7, 42221, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 43814, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[0]? = some ⟨7, 43814, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 43814, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[1]? = some ⟨7, 43814, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 43821, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[0]? = some ⟨7, 43821, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 43821, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[1]? = some ⟨7, 43821, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 43878, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[0]? = some ⟨7, 43878, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 43878, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[1]? = some ⟨7, 43878, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 43884, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[0]? = some ⟨7, 43884, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 43884, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[1]? = some ⟨7, 43884, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 43885, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[0]? = some ⟨7, 43885, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 43885, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[1]? = some ⟨7, 43885, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 43888, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[0]? = some ⟨7, 43888, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 43888, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[1]? = some ⟨7, 43888, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 43889, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart63.property _
    (List.mem_of_getElem? (show keys63[0]? = some ⟨7, 43889, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 43889, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart63.property _
    (List.mem_of_getElem? (show keys63[1]? = some ⟨7, 43889, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 43891, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart64.property _
    (List.mem_of_getElem? (show keys64[0]? = some ⟨7, 43891, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 43891, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart64.property _
    (List.mem_of_getElem? (show keys64[1]? = some ⟨7, 43891, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 43892, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart65.property _
    (List.mem_of_getElem? (show keys65[0]? = some ⟨7, 43892, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 43892, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart65.property _
    (List.mem_of_getElem? (show keys65[1]? = some ⟨7, 43892, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 44006, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart66.property _
    (List.mem_of_getElem? (show keys66[0]? = some ⟨7, 44006, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 44006, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart66.property _
    (List.mem_of_getElem? (show keys66[1]? = some ⟨7, 44006, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 44008, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart67.property _
    (List.mem_of_getElem? (show keys67[0]? = some ⟨7, 44008, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 44008, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart67.property _
    (List.mem_of_getElem? (show keys67[1]? = some ⟨7, 44008, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 44010, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart68.property _
    (List.mem_of_getElem? (show keys68[0]? = some ⟨7, 44010, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 44010, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart68.property _
    (List.mem_of_getElem? (show keys68[1]? = some ⟨7, 44010, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 44012, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart69.property _
    (List.mem_of_getElem? (show keys69[0]? = some ⟨7, 44012, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 44012, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart69.property _
    (List.mem_of_getElem? (show keys69[1]? = some ⟨7, 44012, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 44013, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart70.property _
    (List.mem_of_getElem? (show keys70[0]? = some ⟨7, 44013, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 44013, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart70.property _
    (List.mem_of_getElem? (show keys70[1]? = some ⟨7, 44013, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 44337, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart71.property _
    (List.mem_of_getElem? (show keys71[0]? = some ⟨7, 44337, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 44337, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart71.property _
    (List.mem_of_getElem? (show keys71[1]? = some ⟨7, 44337, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 44339, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart72.property _
    (List.mem_of_getElem? (show keys72[0]? = some ⟨7, 44339, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 44339, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart72.property _
    (List.mem_of_getElem? (show keys72[1]? = some ⟨7, 44339, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 44341, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart73.property _
    (List.mem_of_getElem? (show keys73[0]? = some ⟨7, 44341, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 44341, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart73.property _
    (List.mem_of_getElem? (show keys73[1]? = some ⟨7, 44341, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 44403, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart74.property _
    (List.mem_of_getElem? (show keys74[0]? = some ⟨7, 44403, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 44403, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart74.property _
    (List.mem_of_getElem? (show keys74[1]? = some ⟨7, 44403, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 44460, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart75.property _
    (List.mem_of_getElem? (show keys75[0]? = some ⟨7, 44460, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 44460, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart75.property _
    (List.mem_of_getElem? (show keys75[1]? = some ⟨7, 44460, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 44461, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart76.property _
    (List.mem_of_getElem? (show keys76[0]? = some ⟨7, 44461, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 44461, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart76.property _
    (List.mem_of_getElem? (show keys76[1]? = some ⟨7, 44461, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 44462, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart77.property _
    (List.mem_of_getElem? (show keys77[0]? = some ⟨7, 44462, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 44462, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart77.property _
    (List.mem_of_getElem? (show keys77[1]? = some ⟨7, 44462, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 44463, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart78.property _
    (List.mem_of_getElem? (show keys78[0]? = some ⟨7, 44463, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 44463, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart78.property _
    (List.mem_of_getElem? (show keys78[1]? = some ⟨7, 44463, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 44466, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart79.property _
    (List.mem_of_getElem? (show keys79[0]? = some ⟨7, 44466, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target150 : VerifiedReplayKey :=
  ⟨⟨7, 44466, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart79.property _
    (List.mem_of_getElem? (show keys79[1]? = some ⟨7, 44466, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target151 : VerifiedReplayKey :=
  ⟨⟨7, 44467, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart80.property _
    (List.mem_of_getElem? (show keys80[0]? = some ⟨7, 44467, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target152 : VerifiedReplayKey :=
  ⟨⟨7, 44467, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart80.property _
    (List.mem_of_getElem? (show keys80[1]? = some ⟨7, 44467, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target153 : VerifiedReplayKey :=
  ⟨⟨7, 44470, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart81.property _
    (List.mem_of_getElem? (show keys81[0]? = some ⟨7, 44470, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target154 : VerifiedReplayKey :=
  ⟨⟨7, 44470, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart81.property _
    (List.mem_of_getElem? (show keys81[1]? = some ⟨7, 44470, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target155 : VerifiedReplayKey :=
  ⟨⟨7, 44471, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart82.property _
    (List.mem_of_getElem? (show keys82[0]? = some ⟨7, 44471, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target156 : VerifiedReplayKey :=
  ⟨⟨7, 44471, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart82.property _
    (List.mem_of_getElem? (show keys82[1]? = some ⟨7, 44471, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target157 : VerifiedReplayKey :=
  ⟨⟨7, 44472, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart83.property _
    (List.mem_of_getElem? (show keys83[0]? = some ⟨7, 44472, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target158 : VerifiedReplayKey :=
  ⟨⟨7, 44472, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart83.property _
    (List.mem_of_getElem? (show keys83[1]? = some ⟨7, 44472, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target159 : VerifiedReplayKey :=
  ⟨⟨7, 44473, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart84.property _
    (List.mem_of_getElem? (show keys84[0]? = some ⟨7, 44473, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target160 : VerifiedReplayKey :=
  ⟨⟨7, 44473, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart84.property _
    (List.mem_of_getElem? (show keys84[1]? = some ⟨7, 44473, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target161 : VerifiedReplayKey :=
  ⟨⟨7, 44474, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart85.property _
    (List.mem_of_getElem? (show keys85[0]? = some ⟨7, 44474, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target162 : VerifiedReplayKey :=
  ⟨⟨7, 44474, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart85.property _
    (List.mem_of_getElem? (show keys85[1]? = some ⟨7, 44474, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target163 : VerifiedReplayKey :=
  ⟨⟨7, 44475, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart86.property _
    (List.mem_of_getElem? (show keys86[0]? = some ⟨7, 44475, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target164 : VerifiedReplayKey :=
  ⟨⟨7, 44475, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart86.property _
    (List.mem_of_getElem? (show keys86[1]? = some ⟨7, 44475, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target165 : VerifiedReplayKey :=
  ⟨⟨7, 44476, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart87.property _
    (List.mem_of_getElem? (show keys87[0]? = some ⟨7, 44476, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target166 : VerifiedReplayKey :=
  ⟨⟨7, 44476, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart87.property _
    (List.mem_of_getElem? (show keys87[1]? = some ⟨7, 44476, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target167 : VerifiedReplayKey :=
  ⟨⟨7, 44477, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart88.property _
    (List.mem_of_getElem? (show keys88[0]? = some ⟨7, 44477, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target168 : VerifiedReplayKey :=
  ⟨⟨7, 44477, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart88.property _
    (List.mem_of_getElem? (show keys88[1]? = some ⟨7, 44477, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target169 : VerifiedReplayKey :=
  ⟨⟨7, 44478, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart89.property _
    (List.mem_of_getElem? (show keys89[0]? = some ⟨7, 44478, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target170 : VerifiedReplayKey :=
  ⟨⟨7, 44478, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart89.property _
    (List.mem_of_getElem? (show keys89[1]? = some ⟨7, 44478, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target171 : VerifiedReplayKey :=
  ⟨⟨7, 44479, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart90.property _
    (List.mem_of_getElem? (show keys90[0]? = some ⟨7, 44479, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target172 : VerifiedReplayKey :=
  ⟨⟨7, 44479, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart90.property _
    (List.mem_of_getElem? (show keys90[1]? = some ⟨7, 44479, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (1672097) 67108864, #[(⟨6, 694, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2859, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2937, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6890, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target15, maskMove0), (target52, maskMove1), (target55, maskMove2), (target65, maskMove3), (target69, maskMove4), (target79, maskMove5), (target81, maskMove6), (target89, maskMove7), (target91, maskMove8), (target73, maskMove9), (target75, maskMove10), (target93, maskMove11), (target95, maskMove12), (target117, maskMove13), (target119, maskMove14), (target129, maskMove15), (target131, maskMove16), (target101, maskMove17), (target103, maskMove18), (target109, maskMove19), (target123, maskMove20), (target141, maskMove21), (target143, maskMove22), (target145, maskMove23), (target147, maskMove24), (target137, maskMove25), (target139, maskMove26), (target153, maskMove27), (target155, maskMove28), (target165, maskMove29), (target167, maskMove30), (target169, maskMove31), (target171, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-2161565) 67108864, #[(⟨6, 694, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6821, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target14, maskMove0), (target57, maskMove33), (target61, maskMove34), (target67, maskMove35), (target71, maskMove36), (target79, maskMove5), (target81, maskMove6), (target89, maskMove7), (target91, maskMove8), (target106, maskMove37), (target107, maskMove38), (target111, maskMove39), (target113, maskMove40), (target117, maskMove13), (target119, maskMove14), (target129, maskMove15), (target131, maskMove16), (target115, maskMove41), (target125, maskMove42), (target121, maskMove43), (target127, maskMove44), (target141, maskMove21), (target143, maskMove22), (target145, maskMove23), (target147, maskMove24), (target157, maskMove45), (target159, maskMove46), (target161, maskMove47), (target163, maskMove48), (target165, maskMove29), (target167, maskMove30), (target169, maskMove31), (target171, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex3 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-2274205) 67108864, #[(⟨6, 694, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6826, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target13, maskMove0), (target60, maskMove49), (target63, maskMove50), (target83, maskMove51), (target87, maskMove52), (target73, maskMove9), (target75, maskMove10), (target93, maskMove11), (target95, maskMove12), (target106, maskMove37), (target107, maskMove38), (target111, maskMove39), (target113, maskMove40), (target117, maskMove13), (target119, maskMove14), (target129, maskMove15), (target131, maskMove16), (target133, maskMove53), (target135, maskMove54), (target149, maskMove55), (target151, maskMove56), (target137, maskMove25), (target139, maskMove26), (target153, maskMove27), (target155, maskMove28), (target157, maskMove45), (target159, maskMove46), (target161, maskMove47), (target163, maskMove48), (target165, maskMove29), (target167, maskMove30), (target169, maskMove31), (target171, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex4 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (1296625) 67108864, #[(⟨6, 694, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39524, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, maskMove0), (target77, maskMove57), (target97, maskMove58), (target85, maskMove59), (target99, maskMove60), (target101, maskMove17), (target103, maskMove18), (target109, maskMove19), (target123, maskMove20), (target115, maskMove41), (target125, maskMove42), (target121, maskMove43), (target127, maskMove44), (target141, maskMove21), (target143, maskMove22), (target145, maskMove23), (target147, maskMove24), (target133, maskMove53), (target135, maskMove54), (target149, maskMove55), (target151, maskMove56), (target137, maskMove25), (target139, maskMove26), (target153, maskMove27), (target155, maskMove28), (target157, maskMove45), (target159, maskMove46), (target161, maskMove47), (target163, maskMove48), (target165, maskMove29), (target167, maskMove30), (target169, maskMove31), (target171, maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex5 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-1107085) 8388608, #[(⟨5, 185, 3, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 185, 3, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 694, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5875, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, maskMove61), (target21, maskMove62), (target25, maskMove63), (target27, maskMove64), (target31, maskMove65), (target30, maskMove66), (target33, maskMove67), (target38, maskMove68), (target39, maskMove69), (target34, maskMove70), (target42, maskMove71), (target36, maskMove72), (target44, maskMove73), (target46, maskMove74), (target47, maskMove75), (target48, maskMove76), (target49, maskMove77)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-2696807) 33554432, #[(⟨5, 185, 3, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 185, 3, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 633, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1788, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5907, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5941, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, maskMove61), (target10, maskMove78), (target24, maskMove79), (target25, maskMove63), (target31, maskMove65), (target26, maskMove80), (target32, maskMove81), (target33, maskMove67), (target39, maskMove69), (target40, maskMove82), (target41, maskMove83), (target42, maskMove71), (target44, maskMove73), (target43, maskMove84), (target45, maskMove85), (target47, maskMove75), (target49, maskMove77)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-25413) 262144, #[(⟨5, 185, 3, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 185, 3, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 663, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5873, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 926, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, maskMove61), (target11, maskMove86), (target24, maskMove79), (target27, maskMove64), (target31, maskMove65), (target28, maskMove87), (target32, maskMove81), (target38, maskMove68), (target39, maskMove69), (target29, maskMove88), (target41, maskMove83), (target36, maskMove72), (target44, maskMove73), (target37, maskMove89), (target45, maskMove85), (target48, maskMove76), (target49, maskMove77)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-5659371) 16777216, #[(⟨5, 185, 3, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 185, 3, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 694, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1780, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1788, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5873, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5941, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, maskMove61), (target22, maskMove90), (target26, maskMove80), (target28, maskMove87), (target32, maskMove81), (target30, maskMove66), (target33, maskMove67), (target38, maskMove68), (target39, maskMove69), (target35, maskMove91), (target43, maskMove84), (target37, maskMove89), (target45, maskMove85), (target46, maskMove74), (target47, maskMove75), (target48, maskMove76), (target49, maskMove77)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-114285) 2097152, #[(⟨5, 185, 3, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 185, 3, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 760, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5941, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5941, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, maskMove61), (target23, maskMove92), (target40, maskMove82), (target29, maskMove88), (target41, maskMove83), (target34, maskMove70), (target42, maskMove71), (target36, maskMove72), (target44, maskMove73), (target35, maskMove91), (target43, maskMove84), (target37, maskMove89), (target45, maskMove85), (target46, maskMove74), (target47, maskMove75), (target48, maskMove76), (target49, maskMove77)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-4061483) 67108864, #[(⟨6, 694, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2422, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2937, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target21, maskMove0), (target50, maskMove93), (target54, maskMove94), (target56, maskMove2), (target70, maskMove4), (target62, maskMove34), (target72, maskMove36), (target82, maskMove6), (target92, maskMove8), (target64, maskMove50), (target88, maskMove52), (target76, maskMove10), (target96, maskMove12), (target108, maskMove38), (target114, maskMove40), (target120, maskMove14), (target132, maskMove16), (target98, maskMove58), (target100, maskMove60), (target104, maskMove18), (target124, maskMove20), (target126, maskMove42), (target128, maskMove44), (target144, maskMove22), (target148, maskMove24), (target136, maskMove54), (target152, maskMove56), (target140, maskMove26), (target156, maskMove28), (target160, maskMove46), (target164, maskMove48), (target168, maskMove30), (target172, maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-3587729) 67108864, #[(⟨6, 694, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2546, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6890, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target20, maskMove0), (target51, maskMove95), (target54, maskMove94), (target66, maskMove3), (target70, maskMove4), (target68, maskMove35), (target72, maskMove36), (target90, maskMove7), (target92, maskMove8), (target84, maskMove51), (target88, maskMove52), (target94, maskMove11), (target96, maskMove12), (target112, maskMove39), (target114, maskMove40), (target130, maskMove15), (target132, maskMove16), (target86, maskMove59), (target100, maskMove60), (target110, maskMove19), (target124, maskMove20), (target122, maskMove43), (target128, maskMove44), (target146, maskMove23), (target148, maskMove24), (target150, maskMove55), (target152, maskMove56), (target154, maskMove27), (target156, maskMove28), (target162, maskMove47), (target164, maskMove48), (target170, maskMove31), (target172, maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (2124767) 67108864, #[(⟨6, 694, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2859, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2937, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6890, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target19, maskMove0), (target53, maskMove1), (target56, maskMove2), (target66, maskMove3), (target70, maskMove4), (target80, maskMove5), (target82, maskMove6), (target90, maskMove7), (target92, maskMove8), (target74, maskMove9), (target76, maskMove10), (target94, maskMove11), (target96, maskMove12), (target118, maskMove13), (target120, maskMove14), (target130, maskMove15), (target132, maskMove16), (target102, maskMove17), (target104, maskMove18), (target110, maskMove19), (target124, maskMove20), (target142, maskMove21), (target144, maskMove22), (target146, maskMove23), (target148, maskMove24), (target138, maskMove25), (target140, maskMove26), (target154, maskMove27), (target156, maskMove28), (target166, maskMove29), (target168, maskMove30), (target170, maskMove31), (target172, maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (554207) 33554432, #[(⟨6, 694, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6821, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target18, maskMove0), (target58, maskMove33), (target62, maskMove34), (target68, maskMove35), (target72, maskMove36), (target80, maskMove5), (target82, maskMove6), (target90, maskMove7), (target92, maskMove8), (target105, maskMove37), (target108, maskMove38), (target112, maskMove39), (target114, maskMove40), (target118, maskMove13), (target120, maskMove14), (target130, maskMove15), (target132, maskMove16), (target116, maskMove41), (target126, maskMove42), (target122, maskMove43), (target128, maskMove44), (target142, maskMove21), (target144, maskMove22), (target146, maskMove23), (target148, maskMove24), (target158, maskMove45), (target160, maskMove46), (target162, maskMove47), (target164, maskMove48), (target166, maskMove29), (target168, maskMove30), (target170, maskMove31), (target172, maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex3 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-146529) 67108864, #[(⟨6, 694, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6826, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target17, maskMove0), (target59, maskMove49), (target64, maskMove50), (target84, maskMove51), (target88, maskMove52), (target74, maskMove9), (target76, maskMove10), (target94, maskMove11), (target96, maskMove12), (target105, maskMove37), (target108, maskMove38), (target112, maskMove39), (target114, maskMove40), (target118, maskMove13), (target120, maskMove14), (target130, maskMove15), (target132, maskMove16), (target134, maskMove53), (target136, maskMove54), (target150, maskMove55), (target152, maskMove56), (target138, maskMove25), (target140, maskMove26), (target154, maskMove27), (target156, maskMove28), (target158, maskMove45), (target160, maskMove46), (target162, maskMove47), (target164, maskMove48), (target166, maskMove29), (target168, maskMove30), (target170, maskMove31), (target172, maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex4 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (2917905) 67108864, #[(⟨6, 694, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39524, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target16, maskMove0), (target78, maskMove57), (target98, maskMove58), (target86, maskMove59), (target100, maskMove60), (target102, maskMove17), (target104, maskMove18), (target110, maskMove19), (target124, maskMove20), (target116, maskMove41), (target126, maskMove42), (target122, maskMove43), (target128, maskMove44), (target142, maskMove21), (target144, maskMove22), (target146, maskMove23), (target148, maskMove24), (target134, maskMove53), (target136, maskMove54), (target150, maskMove55), (target152, maskMove56), (target138, maskMove25), (target140, maskMove26), (target154, maskMove27), (target156, maskMove28), (target158, maskMove45), (target160, maskMove46), (target162, maskMove47), (target164, maskMove48), (target166, maskMove29), (target168, maskMove30), (target170, maskMove31), (target172, maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex5 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 2), #[1, 0, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-1055513) 67108864, #[(⟨3, 7, 0, 1, #[1, 0, 1]⟩, 1), (⟨3, 7, 0, 1, #[1, 0, 2]⟩, -1), (⟨4, 15, 0, 3, #[1, 1, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[1, 1, 0, 0]⟩, -1), (⟨4, 31, 1, 3, #[0, 1, 1, 0]⟩, -1), (⟨4, 63, 0, 1, #[1, 0, 1, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, maskMove96), (target1, maskMove97), (target2, maskMove98), (target3, maskMove99), (target4, maskMove100)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 2 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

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

end EN.Certificate.ReplayDegreeRows.Rows04944
