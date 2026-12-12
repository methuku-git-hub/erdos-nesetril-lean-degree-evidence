module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size5Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part001
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows04192

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def maskMove0 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove1 : CheckedMaskMove where
  level := 3
  source := 535
  destination := 185
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove2 : CheckedMaskMove where
  level := 3
  source := 543
  destination := 207
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove3 : CheckedMaskMove where
  level := 3
  source := 599
  destination := 221
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove4 : CheckedMaskMove where
  level := 3
  source := 607
  destination := 223
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove5 : CheckedMaskMove where
  level := 3
  source := 791
  destination := 221
  witness := ⟨#[1, 4, 0, 2, 3], #[2, 0, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove6 : CheckedMaskMove where
  level := 3
  source := 799
  destination := 223
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove7 : CheckedMaskMove where
  level := 3
  source := 855
  destination := 254
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove8 : CheckedMaskMove where
  level := 3
  source := 863
  destination := 255
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove9 : CheckedMaskMove where
  level := 3
  source := 87
  destination := 59
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove10 : CheckedMaskMove where
  level := 3
  source := 95
  destination := 63
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove11 : CheckedMaskMove where
  level := 3
  source := 343
  destination := 187
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove12 : CheckedMaskMove where
  level := 3
  source := 351
  destination := 191
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove13 : CheckedMaskMove where
  level := 3
  source := 279
  destination := 59
  witness := ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove14 : CheckedMaskMove where
  level := 3
  source := 287
  destination := 63
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove15 : CheckedMaskMove where
  level := 3
  source := 185
  destination := 185
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove16 : CheckedMaskMove where
  level := 4
  source := 873
  destination := 663
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove17 : CheckedMaskMove where
  level := 4
  source := 889
  destination := 761
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove18 : CheckedMaskMove where
  level := 4
  source := 2921
  destination := 923
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove19 : CheckedMaskMove where
  level := 4
  source := 2937
  destination := 1781
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove20 : CheckedMaskMove where
  level := 4
  source := 9065
  destination := 923
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove21 : CheckedMaskMove where
  level := 4
  source := 9081
  destination := 1781
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove22 : CheckedMaskMove where
  level := 4
  source := 11113
  destination := 5873
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove23 : CheckedMaskMove where
  level := 4
  source := 11129
  destination := 5875
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove24 : CheckedMaskMove where
  level := 4
  source := 17257
  destination := 926
  witness := ⟨#[4, 0, 2, 3, 1, 5], #[1, 4, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove25 : CheckedMaskMove where
  level := 4
  source := 17273
  destination := 5911
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove26 : CheckedMaskMove where
  level := 4
  source := 19305
  destination := 1885
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove27 : CheckedMaskMove where
  level := 4
  source := 19321
  destination := 5943
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove28 : CheckedMaskMove where
  level := 4
  source := 25449
  destination := 1885
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove29 : CheckedMaskMove where
  level := 4
  source := 25465
  destination := 5943
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove30 : CheckedMaskMove where
  level := 4
  source := 27497
  destination := 5950
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove31 : CheckedMaskMove where
  level := 4
  source := 27513
  destination := 5951
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove32 : CheckedMaskMove where
  level := 4
  source := 633
  destination := 633
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove33 : CheckedMaskMove where
  level := 4
  source := 2681
  destination := 762
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove34 : CheckedMaskMove where
  level := 4
  source := 8825
  destination := 762
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove35 : CheckedMaskMove where
  level := 4
  source := 10873
  destination := 1788
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove36 : CheckedMaskMove where
  level := 4
  source := 17017
  destination := 5907
  witness := ⟨#[2, 0, 1, 5, 3, 4], #[1, 2, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove37 : CheckedMaskMove where
  level := 4
  source := 19065
  destination := 5941
  witness := ⟨#[2, 1, 0, 5, 4, 3], #[2, 1, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove38 : CheckedMaskMove where
  level := 4
  source := 25209
  destination := 5941
  witness := ⟨#[2, 1, 5, 0, 4, 3], #[3, 1, 0, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove39 : CheckedMaskMove where
  level := 4
  source := 27257
  destination := 5949
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove40 : CheckedMaskMove where
  level := 4
  source := 2665
  destination := 694
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove41 : CheckedMaskMove where
  level := 4
  source := 10857
  destination := 1780
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove42 : CheckedMaskMove where
  level := 4
  source := 19049
  destination := 1881
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove43 : CheckedMaskMove where
  level := 4
  source := 27241
  destination := 5948
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove44 : CheckedMaskMove where
  level := 4
  source := 8809
  destination := 694
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove45 : CheckedMaskMove where
  level := 4
  source := 25193
  destination := 1881
  witness := ⟨#[3, 1, 5, 0, 2, 4], #[3, 1, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove46 : CheckedMaskMove where
  level := 4
  source := 17001
  destination := 760
  witness := ⟨#[4, 1, 2, 3, 0, 5], #[4, 1, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove47 : CheckedMaskMove where
  level := 3
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove48 : CheckedMaskMove where
  level := 3
  source := 543
  destination := 207
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove49 : CheckedMaskMove where
  level := 4
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove50 : CheckedMaskMove where
  level := 4
  source := 319
  destination := 127
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove51 : CheckedMaskMove where
  level := 4
  source := 2111
  destination := 127
  witness := ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove52 : CheckedMaskMove where
  level := 4
  source := 2367
  destination := 639
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove53 : CheckedMaskMove where
  level := 4
  source := 8255
  destination := 671
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove54 : CheckedMaskMove where
  level := 4
  source := 8511
  destination := 703
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove55 : CheckedMaskMove where
  level := 4
  source := 10303
  destination := 703
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove56 : CheckedMaskMove where
  level := 4
  source := 10559
  destination := 767
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove57 : CheckedMaskMove where
  level := 4
  source := 16447
  destination := 671
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove58 : CheckedMaskMove where
  level := 4
  source := 16703
  destination := 703
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove59 : CheckedMaskMove where
  level := 4
  source := 18495
  destination := 703
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove60 : CheckedMaskMove where
  level := 4
  source := 18751
  destination := 767
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove61 : CheckedMaskMove where
  level := 4
  source := 24639
  destination := 927
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove62 : CheckedMaskMove where
  level := 4
  source := 24895
  destination := 959
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove63 : CheckedMaskMove where
  level := 4
  source := 26687
  destination := 959
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove64 : CheckedMaskMove where
  level := 4
  source := 26943
  destination := 1023
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove65 : CheckedMaskMove where
  level := 4
  source := 16431
  destination := 663
  witness := ⟨#[0, 2, 3, 5, 1, 4], #[0, 4, 1, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove66 : CheckedMaskMove where
  level := 4
  source := 16687
  destination := 701
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove67 : CheckedMaskMove where
  level := 4
  source := 18479
  destination := 701
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove68 : CheckedMaskMove where
  level := 4
  source := 18735
  destination := 766
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove69 : CheckedMaskMove where
  level := 4
  source := 24623
  destination := 926
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove70 : CheckedMaskMove where
  level := 4
  source := 24879
  destination := 958
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove71 : CheckedMaskMove where
  level := 4
  source := 26671
  destination := 958
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove72 : CheckedMaskMove where
  level := 4
  source := 26927
  destination := 1022
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove73 : CheckedMaskMove where
  level := 4
  source := 303
  destination := 123
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove74 : CheckedMaskMove where
  level := 4
  source := 2351
  destination := 635
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove75 : CheckedMaskMove where
  level := 4
  source := 8495
  destination := 701
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove76 : CheckedMaskMove where
  level := 4
  source := 10543
  destination := 766
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove77 : CheckedMaskMove where
  level := 4
  source := 2095
  destination := 123
  witness := ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def maskMove78 : CheckedMaskMove where
  level := 4
  source := 10287
  destination := 701
  witness := ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

def keys0 : List PatternKey := [⟨4, 15, 0, 3, #[1, 0, 0, 1]⟩, ⟨4, 15, 0, 3, #[1, 0, 0, 2]⟩, ⟨4, 15, 0, 3, #[1, 0, 1, 0]⟩, ⟨4, 15, 0, 3, #[1, 0, 1, 1]⟩, ⟨4, 15, 0, 3, #[1, 1, 0, 0]⟩, ⟨4, 15, 0, 3, #[1, 1, 0, 1]⟩, ⟨4, 15, 0, 3, #[2, 0, 0, 0]⟩]

theorem keysOK0 : keys0.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size4.keys15.contains k) = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size4.keys15_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK0 k hk))⟩

def keys1 : List PatternKey := [⟨5, 31, 0, 4, #[0, 0, 0, 0, 2]⟩, ⟨5, 31, 0, 4, #[0, 0, 1, 0, 1]⟩, ⟨5, 31, 0, 4, #[0, 1, 0, 0, 1]⟩, ⟨5, 31, 0, 4, #[1, 0, 0, 0, 0]⟩, ⟨5, 31, 0, 4, #[1, 0, 0, 0, 1]⟩]

theorem keysOK1 : keys1.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys31.contains k) = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys31_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK1 k hk))⟩

def keys2 : List PatternKey := [⟨5, 59, 0, 1, #[0, 1, 0, 0, 0]⟩, ⟨5, 59, 0, 1, #[0, 1, 0, 1, 0]⟩, ⟨5, 59, 1, 4, #[0, 1, 0, 0, 0]⟩, ⟨5, 59, 1, 4, #[0, 1, 0, 1, 0]⟩]

theorem keysOK2 : keys2.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys59.contains k) = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys59_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK2 k hk))⟩

def keys3 : List PatternKey := [⟨5, 63, 0, 4, #[1, 0, 0, 0, 0]⟩, ⟨5, 63, 0, 4, #[1, 0, 0, 0, 1]⟩, ⟨5, 63, 1, 4, #[1, 0, 0, 0, 0]⟩, ⟨5, 63, 1, 4, #[1, 0, 0, 0, 1]⟩]

theorem keysOK3 : keys3.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys63.contains k) = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys63_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK3 k hk))⟩

def keys4 : List PatternKey := [⟨5, 185, 4, 7, #[0, 1, 0, 0, 0]⟩, ⟨5, 185, 4, 7, #[0, 1, 0, 0, 1]⟩, ⟨5, 185, 4, 7, #[0, 1, 0, 1, 0]⟩, ⟨5, 185, 4, 7, #[0, 1, 1, 0, 0]⟩, ⟨5, 185, 4, 7, #[0, 2, 0, 0, 0]⟩, ⟨5, 185, 4, 7, #[1, 1, 0, 0, 0]⟩]

theorem keysOK4 : keys4.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys185.contains k) = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys185_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK4 k hk))⟩

def keys5 : List PatternKey := [⟨5, 187, 0, 4, #[1, 0, 0, 0, 0]⟩, ⟨5, 187, 0, 4, #[1, 0, 0, 0, 1]⟩]

theorem keysOK5 : keys5.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys187.contains k) = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys187_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK5 k hk))⟩

def keys6 : List PatternKey := [⟨5, 191, 0, 4, #[1, 0, 0, 0, 0]⟩, ⟨5, 191, 0, 4, #[1, 0, 0, 0, 1]⟩]

theorem keysOK6 : keys6.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys191.contains k) = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys191_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK6 k hk))⟩

def keys7 : List PatternKey := [⟨5, 207, 0, 6, #[1, 0, 0, 0, 0]⟩, ⟨5, 207, 0, 6, #[1, 0, 0, 1, 0]⟩]

theorem keysOK7 : keys7.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys207.contains k) = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys207_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK7 k hk))⟩

def keys8 : List PatternKey := [⟨5, 221, 0, 3, #[0, 1, 0, 0, 0]⟩, ⟨5, 221, 0, 3, #[0, 1, 1, 0, 0]⟩, ⟨5, 221, 3, 6, #[0, 1, 0, 0, 0]⟩, ⟨5, 221, 3, 6, #[0, 1, 1, 0, 0]⟩]

theorem keysOK8 : keys8.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys221.contains k) = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys221_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK8 k hk))⟩

def keys9 : List PatternKey := [⟨5, 223, 0, 6, #[1, 0, 0, 0, 0]⟩, ⟨5, 223, 0, 6, #[1, 0, 0, 1, 0]⟩, ⟨5, 223, 2, 7, #[1, 0, 0, 0, 0]⟩, ⟨5, 223, 2, 7, #[1, 0, 0, 0, 1]⟩]

theorem keysOK9 : keys9.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys223.contains k) = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys223_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK9 k hk))⟩

def keys10 : List PatternKey := [⟨5, 254, 1, 7, #[1, 0, 0, 0, 0]⟩, ⟨5, 254, 1, 7, #[1, 0, 0, 0, 1]⟩]

theorem keysOK10 : keys10.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys254.contains k) = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys254_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK10 k hk))⟩

def keys11 : List PatternKey := [⟨5, 255, 1, 7, #[1, 0, 0, 0, 0]⟩, ⟨5, 255, 1, 7, #[1, 0, 0, 0, 1]⟩]

theorem keysOK11 : keys11.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size5.keys255.contains k) = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size5.keys255_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK11 k hk))⟩

def keys12 : List PatternKey := [⟨6, 63, 0, 5, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK12 : keys12.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys63.contains k) = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys63_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK12 k hk))⟩

def keys13 : List PatternKey := [⟨6, 123, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 123, 1, 5, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK13 : keys13.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys123.contains k) = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys123_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK13 k hk))⟩

def keys14 : List PatternKey := [⟨6, 127, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 127, 1, 5, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK14 : keys14.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys127.contains k) = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys127_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK14 k hk))⟩

def keys15 : List PatternKey := [⟨6, 633, 5, 9, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK15 : keys15.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys633.contains k) = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys633_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK15 k hk))⟩

def keys16 : List PatternKey := [⟨6, 635, 0, 5, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK16 : keys16.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys635.contains k) = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys635_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK16 k hk))⟩

def keys17 : List PatternKey := [⟨6, 639, 0, 5, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK17 : keys17.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys639.contains k) = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys639_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK17 k hk))⟩

def keys18 : List PatternKey := [⟨6, 663, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 663, 1, 9, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : keys18.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys663.contains k) = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys663_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK18 k hk))⟩

def keys19 : List PatternKey := [⟨6, 671, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 671, 0, 7, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK19 : keys19.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys671.contains k) = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys671_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK19 k hk))⟩

def keys20 : List PatternKey := [⟨6, 694, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 694, 2, 9, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK20 : keys20.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys694.contains k) = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys694_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK20 k hk))⟩

def keys21 : List PatternKey := [⟨6, 701, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 701, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 701, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 701, 3, 7, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK21 : keys21.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys701.contains k) = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys701_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK21 k hk))⟩

def keys22 : List PatternKey := [⟨6, 703, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 703, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 703, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 703, 2, 9, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK22 : keys22.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys703.contains k) = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys703_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK22 k hk))⟩

def keys23 : List PatternKey := [⟨6, 760, 5, 9, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK23 : keys23.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys760.contains k) = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys760_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK23 k hk))⟩

def keys24 : List PatternKey := [⟨6, 761, 5, 9, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK24 : keys24.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys761.contains k) = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys761_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK24 k hk))⟩

def keys25 : List PatternKey := [⟨6, 762, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 762, 6, 9, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK25 : keys25.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys762.contains k) = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys762_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK25 k hk))⟩

def keys26 : List PatternKey := [⟨6, 766, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 766, 1, 9, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK26 : keys26.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys766.contains k) = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys766_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK26 k hk))⟩

def keys27 : List PatternKey := [⟨6, 767, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 767, 1, 9, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK27 : keys27.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys767.contains k) = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys767_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK27 k hk))⟩

def keys28 : List PatternKey := [⟨6, 923, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 923, 3, 7, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : keys28.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys923.contains k) = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys923_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK28 k hk))⟩

def keys29 : List PatternKey := [⟨6, 926, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 926, 1, 9, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : keys29.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys926.contains k) = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys926_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK29 k hk))⟩

def keys30 : List PatternKey := [⟨6, 927, 1, 9, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK30 : keys30.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys927.contains k) = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys927_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK30 k hk))⟩

def keys31 : List PatternKey := [⟨6, 958, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 958, 2, 9, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK31 : keys31.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys958.contains k) = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys958_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK31 k hk))⟩

def keys32 : List PatternKey := [⟨6, 959, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 959, 2, 9, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK32 : keys32.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys959.contains k) = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys959_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK32 k hk))⟩

def keys33 : List PatternKey := [⟨6, 1022, 1, 9, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK33 : keys33.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1022.contains k) = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1022_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK33 k hk))⟩

def keys34 : List PatternKey := [⟨6, 1023, 1, 9, #[0, 0, 0, 0, 0, 1]⟩]

theorem keysOK34 : keys34.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1023.contains k) = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1023_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK34 k hk))⟩

def keys35 : List PatternKey := [⟨6, 1780, 5, 6, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK35 : keys35.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1780.contains k) = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1780_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK35 k hk))⟩

def keys36 : List PatternKey := [⟨6, 1781, 5, 10, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 1781, 7, 10, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK36 : keys36.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1781.contains k) = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1781_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK36 k hk))⟩

def keys37 : List PatternKey := [⟨6, 1788, 5, 6, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK37 : keys37.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1788.contains k) = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1788_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK37 k hk))⟩

def keys38 : List PatternKey := [⟨6, 1881, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 1881, 4, 8, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK38 : keys38.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1881.contains k) = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK38 k hk))⟩

def keys39 : List PatternKey := [⟨6, 1885, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 1885, 4, 8, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : keys39.all (fun k => EN.Certificate.ReplayCatalogueKeys.Size6.keys1885.contains k) = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, fun k hk => EN.Certificate.ReplayCatalogueKeys.Size6.keys1885_valid k
    (List.contains_iff_mem.mp (List.all_eq_true.mp keysOK39 k hk))⟩

def keys40 : List PatternKey := [⟨6, 5873, 5, 9, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsWithActionsOK (5873 : ActiveMask 4) ReplayCompact.Counts6.actions120 keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsWithActionsOK_sound (5873 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions120 ReplayCompact.Counts6.actionsOK120 _ keysOK40⟩

def keys41 : List PatternKey := [⟨6, 5875, 6, 12, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsWithActionsOK (5875 : ActiveMask 4) ReplayCompact.Counts6.actions121 keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsWithActionsOK_sound (5875 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions121 ReplayCompact.Counts6.actionsOK121 _ keysOK41⟩

def keys42 : List PatternKey := [⟨6, 5907, 0, 8, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsWithActionsOK (5907 : ActiveMask 4) ReplayCompact.Counts6.actions125 keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsWithActionsOK_sound (5907 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions125 ReplayCompact.Counts6.actionsOK125 _ keysOK42⟩

def keys43 : List PatternKey := [⟨6, 5911, 0, 8, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : sharedTargetsWithActionsOK (5911 : ActiveMask 4) ReplayCompact.Counts6.actions126 keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, sharedTargetsWithActionsOK_sound (5911 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions126 ReplayCompact.Counts6.actionsOK126 _ keysOK43⟩

def keys44 : List PatternKey := [⟨6, 5941, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5941, 4, 8, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK44 : sharedTargetsWithActionsOK (5941 : ActiveMask 4) ReplayCompact.Counts6.actions128 keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, sharedTargetsWithActionsOK_sound (5941 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions128 ReplayCompact.Counts6.actionsOK128 _ keysOK44⟩

def keys45 : List PatternKey := [⟨6, 5943, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5943, 4, 8, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : sharedTargetsWithActionsOK (5943 : ActiveMask 4) ReplayCompact.Counts6.actions129 keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, sharedTargetsWithActionsOK_sound (5943 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions129 ReplayCompact.Counts6.actionsOK129 _ keysOK45⟩

def keys46 : List PatternKey := [⟨6, 5948, 2, 12, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : sharedTargetsWithActionsOK (5948 : ActiveMask 4) ReplayCompact.Counts6.actions130 keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, sharedTargetsWithActionsOK_sound (5948 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions130 ReplayCompact.Counts6.actionsOK130 _ keysOK46⟩

def keys47 : List PatternKey := [⟨6, 5949, 9, 12, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK47 : sharedTargetsWithActionsOK (5949 : ActiveMask 4) ReplayCompact.Counts6.actions131 keys47 = true := by
  decide +kernel

def targetPart47 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys47, sharedTargetsWithActionsOK_sound (5949 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions131 ReplayCompact.Counts6.actionsOK131 _ keysOK47⟩

def keys48 : List PatternKey := [⟨6, 5950, 2, 12, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK48 : sharedTargetsWithActionsOK (5950 : ActiveMask 4) ReplayCompact.Counts6.actions132 keys48 = true := by
  decide +kernel

def targetPart48 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys48, sharedTargetsWithActionsOK_sound (5950 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions132 ReplayCompact.Counts6.actionsOK132 _ keysOK48⟩

def keys49 : List PatternKey := [⟨6, 5951, 9, 12, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK49 : sharedTargetsWithActionsOK (5951 : ActiveMask 4) ReplayCompact.Counts6.actions133 keys49 = true := by
  decide +kernel

def targetPart49 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys49, sharedTargetsWithActionsOK_sound (5951 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions133 ReplayCompact.Counts6.actionsOK133 _ keysOK49⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨4, 15, 0, 3, #[1, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[0]? = some ⟨4, 15, 0, 3, #[1, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨4, 15, 0, 3, #[1, 0, 0, 2]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[1]? = some ⟨4, 15, 0, 3, #[1, 0, 0, 2]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨4, 15, 0, 3, #[1, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[2]? = some ⟨4, 15, 0, 3, #[1, 0, 1, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨4, 15, 0, 3, #[1, 0, 1, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[3]? = some ⟨4, 15, 0, 3, #[1, 0, 1, 1]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨4, 15, 0, 3, #[1, 1, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[4]? = some ⟨4, 15, 0, 3, #[1, 1, 0, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨4, 15, 0, 3, #[1, 1, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[5]? = some ⟨4, 15, 0, 3, #[1, 1, 0, 1]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨4, 15, 0, 3, #[2, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[6]? = some ⟨4, 15, 0, 3, #[2, 0, 0, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨5, 31, 0, 4, #[0, 0, 0, 0, 2]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨5, 31, 0, 4, #[0, 0, 0, 0, 2]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨5, 31, 0, 4, #[0, 0, 1, 0, 1]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨5, 31, 0, 4, #[0, 0, 1, 0, 1]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨5, 31, 0, 4, #[0, 1, 0, 0, 1]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[2]? = some ⟨5, 31, 0, 4, #[0, 1, 0, 0, 1]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨5, 31, 0, 4, #[1, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[3]? = some ⟨5, 31, 0, 4, #[1, 0, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨5, 31, 0, 4, #[1, 0, 0, 0, 1]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[4]? = some ⟨5, 31, 0, 4, #[1, 0, 0, 0, 1]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨5, 59, 0, 1, #[0, 1, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨5, 59, 0, 1, #[0, 1, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨5, 59, 0, 1, #[0, 1, 0, 1, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨5, 59, 0, 1, #[0, 1, 0, 1, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨5, 59, 1, 4, #[0, 1, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[2]? = some ⟨5, 59, 1, 4, #[0, 1, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨5, 59, 1, 4, #[0, 1, 0, 1, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[3]? = some ⟨5, 59, 1, 4, #[0, 1, 0, 1, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨5, 63, 0, 4, #[1, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨5, 63, 0, 4, #[1, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨5, 63, 0, 4, #[1, 0, 0, 0, 1]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨5, 63, 0, 4, #[1, 0, 0, 0, 1]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨5, 63, 1, 4, #[1, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[2]? = some ⟨5, 63, 1, 4, #[1, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨5, 63, 1, 4, #[1, 0, 0, 0, 1]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[3]? = some ⟨5, 63, 1, 4, #[1, 0, 0, 0, 1]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨5, 185, 4, 7, #[0, 1, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨5, 185, 4, 7, #[0, 1, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨5, 185, 4, 7, #[0, 1, 0, 0, 1]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨5, 185, 4, 7, #[0, 1, 0, 0, 1]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨5, 185, 4, 7, #[0, 1, 0, 1, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[2]? = some ⟨5, 185, 4, 7, #[0, 1, 0, 1, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨5, 185, 4, 7, #[0, 1, 1, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[3]? = some ⟨5, 185, 4, 7, #[0, 1, 1, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨5, 185, 4, 7, #[0, 2, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[4]? = some ⟨5, 185, 4, 7, #[0, 2, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨5, 185, 4, 7, #[1, 1, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[5]? = some ⟨5, 185, 4, 7, #[1, 1, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨5, 187, 0, 4, #[1, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨5, 187, 0, 4, #[1, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨5, 187, 0, 4, #[1, 0, 0, 0, 1]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨5, 187, 0, 4, #[1, 0, 0, 0, 1]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨5, 191, 0, 4, #[1, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨5, 191, 0, 4, #[1, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨5, 191, 0, 4, #[1, 0, 0, 0, 1]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨5, 191, 0, 4, #[1, 0, 0, 0, 1]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨5, 207, 0, 6, #[1, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨5, 207, 0, 6, #[1, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨5, 207, 0, 6, #[1, 0, 0, 1, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨5, 207, 0, 6, #[1, 0, 0, 1, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨5, 221, 0, 3, #[0, 1, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨5, 221, 0, 3, #[0, 1, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨5, 221, 0, 3, #[0, 1, 1, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨5, 221, 0, 3, #[0, 1, 1, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨5, 221, 3, 6, #[0, 1, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨5, 221, 3, 6, #[0, 1, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨5, 221, 3, 6, #[0, 1, 1, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[3]? = some ⟨5, 221, 3, 6, #[0, 1, 1, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨5, 223, 0, 6, #[1, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨5, 223, 0, 6, #[1, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨5, 223, 0, 6, #[1, 0, 0, 1, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨5, 223, 0, 6, #[1, 0, 0, 1, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨5, 223, 2, 7, #[1, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨5, 223, 2, 7, #[1, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨5, 223, 2, 7, #[1, 0, 0, 0, 1]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[3]? = some ⟨5, 223, 2, 7, #[1, 0, 0, 0, 1]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨5, 254, 1, 7, #[1, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨5, 254, 1, 7, #[1, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨5, 254, 1, 7, #[1, 0, 0, 0, 1]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨5, 254, 1, 7, #[1, 0, 0, 0, 1]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨5, 255, 1, 7, #[1, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨5, 255, 1, 7, #[1, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨5, 255, 1, 7, #[1, 0, 0, 0, 1]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨5, 255, 1, 7, #[1, 0, 0, 0, 1]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨6, 63, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨6, 63, 0, 5, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨6, 123, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨6, 123, 0, 5, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨6, 123, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨6, 123, 1, 5, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨6, 127, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨6, 127, 0, 5, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨6, 127, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨6, 127, 1, 5, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨6, 633, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨6, 633, 5, 9, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨6, 635, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨6, 635, 0, 5, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨6, 639, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨6, 639, 0, 5, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨6, 663, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨6, 663, 1, 9, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨6, 663, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨6, 663, 1, 9, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨6, 671, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨6, 671, 0, 7, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨6, 671, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨6, 671, 0, 7, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨6, 694, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨6, 694, 1, 2, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨6, 694, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨6, 694, 2, 9, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨6, 701, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨6, 701, 0, 7, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨6, 701, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨6, 701, 0, 7, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨6, 701, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[2]? = some ⟨6, 701, 3, 7, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨6, 701, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[3]? = some ⟨6, 701, 3, 7, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨6, 703, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨6, 703, 0, 7, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨6, 703, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨6, 703, 0, 7, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨6, 703, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[2]? = some ⟨6, 703, 2, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨6, 703, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[3]? = some ⟨6, 703, 2, 9, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨6, 760, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨6, 760, 5, 9, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨6, 761, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨6, 761, 5, 9, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨6, 762, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨6, 762, 5, 6, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨6, 762, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨6, 762, 6, 9, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨6, 766, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨6, 766, 1, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨6, 766, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨6, 766, 1, 9, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨6, 767, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨6, 767, 1, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨6, 767, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨6, 767, 1, 9, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨6, 923, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨6, 923, 0, 7, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨6, 923, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨6, 923, 3, 7, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨6, 926, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨6, 926, 1, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨6, 926, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨6, 926, 1, 9, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨6, 927, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨6, 927, 1, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨6, 958, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨6, 958, 1, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨6, 958, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[1]? = some ⟨6, 958, 2, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨6, 959, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨6, 959, 1, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨6, 959, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[1]? = some ⟨6, 959, 2, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨6, 1022, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨6, 1022, 1, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨6, 1023, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨6, 1023, 1, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨6, 1780, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨6, 1780, 5, 6, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨6, 1781, 5, 10, #[0, 1, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨6, 1781, 5, 10, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨6, 1781, 7, 10, #[0, 1, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[1]? = some ⟨6, 1781, 7, 10, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨6, 1788, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨6, 1788, 5, 6, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨6, 1881, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨6, 1881, 0, 4, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨6, 1881, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[1]? = some ⟨6, 1881, 4, 8, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨6, 1885, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨6, 1885, 0, 8, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨6, 1885, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[1]? = some ⟨6, 1885, 4, 8, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨6, 5873, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[0]? = some ⟨6, 5873, 5, 9, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨6, 5875, 6, 12, #[0, 1, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[0]? = some ⟨6, 5875, 6, 12, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨6, 5907, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[0]? = some ⟨6, 5907, 0, 8, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨6, 5911, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[0]? = some ⟨6, 5911, 0, 8, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨6, 5941, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[0]? = some ⟨6, 5941, 0, 4, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨6, 5941, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[1]? = some ⟨6, 5941, 4, 8, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨6, 5943, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[0]? = some ⟨6, 5943, 0, 8, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨6, 5943, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[1]? = some ⟨6, 5943, 4, 8, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨6, 5948, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[0]? = some ⟨6, 5948, 2, 12, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨6, 5949, 9, 12, #[0, 0, 1, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[0]? = some ⟨6, 5949, 9, 12, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨6, 5950, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[0]? = some ⟨6, 5950, 2, 12, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 9, 12, #[0, 0, 1, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[0]? = some ⟨6, 5951, 9, 12, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[1, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-213571) 16777216, #[(⟨4, 15, 0, 3, #[1, 0, 0, 1]⟩, 1), (⟨4, 15, 0, 3, #[1, 0, 0, 2]⟩, -1), (⟨5, 185, 4, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 6, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 0, 3, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 3, 6, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 7, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 7, #[1, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, maskMove0), (target25, maskMove1), (target31, maskMove2), (target33, maskMove3), (target37, maskMove4), (target35, maskMove5), (target39, maskMove6), (target41, maskMove7), (target43, maskMove8)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[1, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-3757) 262144, #[(⟨4, 15, 0, 3, #[1, 0, 0, 1]⟩, 1), (⟨4, 15, 0, 3, #[1, 1, 0, 1]⟩, -1), (⟨5, 59, 0, 1, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 63, 0, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 0, 3, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 0, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 191, 0, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 7, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 7, #[1, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, maskMove0), (target13, maskMove9), (target17, maskMove10), (target27, maskMove11), (target29, maskMove12), (target33, maskMove3), (target37, maskMove4), (target41, maskMove7), (target43, maskMove8)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[1, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (211911) 67108864, #[(⟨4, 15, 0, 3, #[1, 0, 0, 1]⟩, 1), (⟨4, 15, 0, 3, #[1, 0, 1, 1]⟩, -1), (⟨5, 59, 1, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 63, 1, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 3, 6, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 0, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 191, 0, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 7, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 7, #[1, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, maskMove0), (target15, maskMove13), (target19, maskMove14), (target27, maskMove11), (target29, maskMove12), (target35, maskMove5), (target39, maskMove6), (target41, maskMove7), (target43, maskMove8)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 3 ⟨185, (1, 2), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-268487) 33554432, #[(⟨5, 185, 4, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 185, 4, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 663, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 7, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 6, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target24, maskMove15), (target53, maskMove16), (target67, maskMove17), (target74, maskMove18), (target86, maskMove19), (target75, maskMove20), (target87, maskMove21), (target93, maskMove22), (target94, maskMove23), (target77, maskMove24), (target96, maskMove25), (target91, maskMove26), (target99, maskMove27), (target92, maskMove28), (target100, maskMove29), (target103, maskMove30), (target104, maskMove31)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 3 ⟨185, (1, 2), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-1620955) 33554432, #[(⟨5, 185, 4, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 185, 4, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 633, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 7, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 6, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target25, maskMove15), (target49, maskMove32), (target67, maskMove17), (target68, maskMove33), (target86, maskMove19), (target69, maskMove34), (target87, maskMove21), (target88, maskMove35), (target94, maskMove23), (target95, maskMove36), (target96, maskMove25), (target97, maskMove37), (target99, maskMove27), (target98, maskMove38), (target100, maskMove29), (target102, maskMove39), (target104, maskMove31)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 3 ⟨185, (1, 2), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-386363) 16777216, #[(⟨5, 185, 4, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 185, 4, 7, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 694, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5873, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 6, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target23, maskMove15), (target56, maskMove40), (target68, maskMove33), (target74, maskMove18), (target86, maskMove19), (target85, maskMove41), (target88, maskMove35), (target93, maskMove22), (target94, maskMove23), (target89, maskMove42), (target97, maskMove37), (target91, maskMove26), (target99, maskMove27), (target101, maskMove43), (target102, maskMove39), (target103, maskMove30), (target104, maskMove31)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 3 ⟨185, (1, 2), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-690847) 33554432, #[(⟨5, 185, 4, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 185, 4, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 694, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 7, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5873, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 6, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target22, maskMove15), (target57, maskMove44), (target69, maskMove34), (target75, maskMove20), (target87, maskMove21), (target85, maskMove41), (target88, maskMove35), (target93, maskMove22), (target94, maskMove23), (target90, maskMove45), (target98, maskMove38), (target92, maskMove28), (target100, maskMove29), (target101, maskMove43), (target102, maskMove39), (target103, maskMove30), (target104, maskMove31)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 3 ⟨185, (1, 2), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-257305) 67108864, #[(⟨5, 185, 4, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 185, 4, 7, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 760, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target21, maskMove15), (target66, maskMove46), (target95, maskMove36), (target77, maskMove24), (target96, maskMove25), (target89, maskMove42), (target97, maskMove37), (target91, maskMove26), (target99, maskMove27), (target90, maskMove45), (target98, maskMove38), (target92, maskMove28), (target100, maskMove29), (target101, maskMove43), (target102, maskMove39), (target103, maskMove30), (target104, maskMove31)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[1, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-2179515) 67108864, #[(⟨4, 15, 0, 3, #[1, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 3, #[2, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[1, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, maskMove0), (target10, maskMove47), (target16, maskMove10), (target18, maskMove14), (target28, maskMove12), (target30, maskMove48), (target36, maskMove4), (target38, maskMove6), (target42, maskMove8)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[1, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-1648269) 67108864, #[(⟨4, 15, 0, 3, #[1, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 3, #[1, 1, 0, 0]⟩, -1), (⟨5, 59, 0, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[1, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, maskMove0), (target12, maskMove9), (target16, maskMove10), (target26, maskMove11), (target28, maskMove12), (target32, maskMove3), (target36, maskMove4), (target40, maskMove7), (target42, maskMove8)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[1, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (858635) 67108864, #[(⟨4, 15, 0, 3, #[1, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 3, #[1, 0, 1, 0]⟩, -1), (⟨5, 59, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[1, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, maskMove0), (target14, maskMove13), (target18, maskMove14), (target26, maskMove11), (target28, maskMove12), (target34, maskMove5), (target38, maskMove6), (target40, maskMove7), (target42, maskMove8)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[1, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-5221357) 67108864, #[(⟨4, 15, 0, 3, #[1, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 3, #[1, 0, 0, 1]⟩, -1), (⟨5, 185, 4, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[1, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, maskMove0), (target20, maskMove1), (target30, maskMove48), (target32, maskMove3), (target36, maskMove4), (target34, maskMove5), (target38, maskMove6), (target40, maskMove7), (target42, maskMove8)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 3 ⟨31, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (69943) 33554432, #[(⟨5, 31, 0, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 31, 0, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 63, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 671, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 127, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 127, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 639, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 671, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 927, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1023, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, maskMove47), (target44, maskMove49), (target47, maskMove50), (target48, maskMove51), (target51, maskMove52), (target54, maskMove53), (target62, maskMove54), (target64, maskMove55), (target72, maskMove56), (target55, maskMove57), (target63, maskMove58), (target65, maskMove59), (target73, maskMove60), (target78, maskMove61), (target81, maskMove62), (target82, maskMove63), (target84, maskMove64)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 3 ⟨31, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-27683) 67108864, #[(⟨5, 31, 0, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 31, 0, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 663, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 926, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 927, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1023, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, maskMove47), (target52, maskMove65), (target55, maskMove57), (target59, maskMove66), (target63, maskMove58), (target61, maskMove67), (target65, maskMove59), (target71, maskMove68), (target73, maskMove60), (target76, maskMove69), (target78, maskMove61), (target79, maskMove70), (target81, maskMove62), (target80, maskMove71), (target82, maskMove63), (target83, maskMove72), (target84, maskMove64)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex4 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 3 ⟨31, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (143965) 67108864, #[(⟨5, 31, 0, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 31, 0, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 123, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 127, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 635, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 639, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1023, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, maskMove47), (target45, maskMove73), (target47, maskMove50), (target50, maskMove74), (target51, maskMove52), (target58, maskMove75), (target62, maskMove54), (target70, maskMove76), (target72, maskMove56), (target59, maskMove66), (target63, maskMove58), (target71, maskMove68), (target73, maskMove60), (target79, maskMove70), (target81, maskMove62), (target83, maskMove72), (target84, maskMove64)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 3 ⟨31, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-113787) 33554432, #[(⟨5, 31, 0, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 31, 0, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 123, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 127, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 635, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 639, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1023, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, maskMove47), (target46, maskMove77), (target48, maskMove51), (target50, maskMove74), (target51, maskMove52), (target60, maskMove78), (target64, maskMove55), (target70, maskMove76), (target72, maskMove56), (target61, maskMove67), (target65, maskMove59), (target71, maskMove68), (target73, maskMove60), (target80, maskMove71), (target82, maskMove63), (target83, maskMove72), (target84, maskMove64)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04192
