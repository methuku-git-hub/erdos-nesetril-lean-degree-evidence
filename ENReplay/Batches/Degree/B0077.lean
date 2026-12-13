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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694
public import EN.Certificate.ReplayPreparedTargets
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
public import ENReplay.Keys.P014
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P022
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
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
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCompact.Counts3Part000
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007
public import ENReplay.Keys.P001
public import ENReplay.Keys.P031
public import ENReplay.Keys.P037

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows04928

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
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 3
  source := 287
  destination := 63
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 3
  source := 279
  destination := 59
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 3
  source := 185
  destination := 185
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 4
  source := 2665
  destination := 694
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 2681
  destination := 762
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 2921
  destination := 923
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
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
  source := 10857
  destination := 1780
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 10873
  destination := 1788
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 11113
  destination := 5873
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 11129
  destination := 5875
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 19049
  destination := 1881
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 19065
  destination := 5941
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 19305
  destination := 1885
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 19321
  destination := 5943
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 27241
  destination := 5948
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 27257
  destination := 5949
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 4
  source := 27497
  destination := 5950
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 4
  source := 27513
  destination := 5951
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 4
  source := 633
  destination := 633
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 4
  source := 889
  destination := 761
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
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
  source := 9081
  destination := 1781
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 4
  source := 17017
  destination := 5907
  witness := ⟨#[2, 0, 1, 5, 3, 4], #[1, 2, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 4
  source := 17273
  destination := 5911
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 4
  source := 25209
  destination := 5941
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 4
  source := 25465
  destination := 5943
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 4
  source := 873
  destination := 663
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 4
  source := 9065
  destination := 923
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 4
  source := 17257
  destination := 926
  witness := ⟨#[4, 0, 2, 3, 1, 5], #[1, 4, 2, 3, 0, 5]⟩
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
  source := 8809
  destination := 694
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 4
  source := 25193
  destination := 1881
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 4
  source := 17001
  destination := 760
  witness := ⟨#[4, 1, 2, 3, 0, 5], #[4, 1, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 3
  source := 59
  destination := 59
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 4
  source := 363
  destination := 123
  witness := ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 4
  source := 379
  destination := 247
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 4
  source := 2411
  destination := 695
  witness := ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 4
  source := 2427
  destination := 759
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 4
  source := 8555
  destination := 761
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 4
  source := 8571
  destination := 763
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 10603
  destination := 1781
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 4
  source := 10619
  destination := 1783
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 4
  source := 16747
  destination := 701
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 16763
  destination := 763
  witness := ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 18795
  destination := 1751
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 18811
  destination := 1783
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 24939
  destination := 1883
  witness := ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 24955
  destination := 1915
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 26987
  destination := 1917
  witness := ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 27003
  destination := 1919
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 16491
  destination := 694
  witness := ⟨#[2, 0, 3, 5, 1, 4], #[1, 4, 0, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 16507
  destination := 761
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 18539
  destination := 1749
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 18555
  destination := 1781
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 24683
  destination := 1881
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 24699
  destination := 1883
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 26731
  destination := 1916
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 26747
  destination := 1917
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 123
  destination := 123
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 2171
  destination := 695
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 8315
  destination := 701
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 10363
  destination := 1751
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 2155
  destination := 691
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 10347
  destination := 1749
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 8299
  destination := 694
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 694
  destination := 694
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 2422
  destination := 2422
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 3446
  destination := 2926
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 18806
  destination := 2937
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 19830
  destination := 6894
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 133494
  destination := 6830
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 134518
  destination := 7086
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 149878
  destination := 39534
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 150902
  destination := 39662
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 526710
  destination := 6841
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 527734
  destination := 39541
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 543094
  destination := 7093
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 544118
  destination := 39667
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 657782
  destination := 43821
  witness := ⟨#[0, 5, 1, 4, 2, 6, 3], #[0, 2, 4, 6, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 658806
  destination := 43885
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 674166
  destination := 43891
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 675190
  destination := 44013
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 1050998
  destination := 41954
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 1052022
  destination := 41958
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 1067382
  destination := 42221
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 1068406
  destination := 44006
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 5
  source := 1182070
  destination := 44008
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 5
  source := 1183094
  destination := 44010
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 5
  source := 1198454
  destination := 44461
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 5
  source := 1199478
  destination := 44463
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 5
  source := 1575286
  destination := 44339
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 5
  source := 1576310
  destination := 44467
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 5
  source := 1591670
  destination := 44403
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 5
  source := 1592694
  destination := 44471
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 5
  source := 1706358
  destination := 44473
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 5
  source := 1707382
  destination := 44475
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 5
  source := 1722742
  destination := 44477
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 5
  source := 1723766
  destination := 44479
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 5
  source := 3414
  destination := 2546
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 5
  source := 19798
  destination := 6890
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove115 : CheckedMaskMove where
  level := 5
  source := 134486
  destination := 6892
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove116 : CheckedMaskMove where
  level := 5
  source := 150870
  destination := 39658
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove117 : CheckedMaskMove where
  level := 5
  source := 527702
  destination := 39537
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove118 : CheckedMaskMove where
  level := 5
  source := 544086
  destination := 39665
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove119 : CheckedMaskMove where
  level := 5
  source := 658774
  destination := 43884
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove120 : CheckedMaskMove where
  level := 5
  source := 675158
  destination := 44012
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove121 : CheckedMaskMove where
  level := 5
  source := 1051990
  destination := 39540
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove122 : CheckedMaskMove where
  level := 5
  source := 1068374
  destination := 43878
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove123 : CheckedMaskMove where
  level := 5
  source := 1183062
  destination := 43892
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove124 : CheckedMaskMove where
  level := 5
  source := 1199446
  destination := 44462
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove125 : CheckedMaskMove where
  level := 5
  source := 1576278
  destination := 44466
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove126 : CheckedMaskMove where
  level := 5
  source := 1592662
  destination := 44470
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove127 : CheckedMaskMove where
  level := 5
  source := 1707350
  destination := 44474
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove128 : CheckedMaskMove where
  level := 5
  source := 1723734
  destination := 44478
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 3), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-576747) 16777216, #[(⟨4, 15, 0, 2, #[0, 1, 0, 1]⟩, 1), (⟨4, 15, 0, 2, #[0, 2, 0, 1]⟩, -1), (⟨5, 59, 0, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 221, 0, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 63, 0, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 187, 0, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 191, 0, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00345, maskMove0), (EN.Certificate.SharedKeys.v01152, maskMove1), (EN.Certificate.SharedKeys.v01491, maskMove2), (EN.Certificate.SharedKeys.v02076, maskMove3), (EN.Certificate.SharedKeys.v02316, maskMove4), (EN.Certificate.SharedKeys.v02577, maskMove5), (EN.Certificate.SharedKeys.v02831, maskMove6), (EN.Certificate.SharedKeys.v03133, maskMove7), (EN.Certificate.SharedKeys.v03379, maskMove8)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 3), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-536755) 16777216, #[(⟨4, 15, 0, 2, #[0, 1, 0, 1]⟩, 1), (⟨4, 15, 0, 2, #[0, 1, 0, 2]⟩, -1), (⟨5, 185, 0, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 207, 0, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 223, 2, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00340, maskMove0), (EN.Certificate.SharedKeys.v01882, maskMove9), (EN.Certificate.SharedKeys.v02444, maskMove10), (EN.Certificate.SharedKeys.v02577, maskMove5), (EN.Certificate.SharedKeys.v02831, maskMove6), (EN.Certificate.SharedKeys.v02645, maskMove11), (EN.Certificate.SharedKeys.v02948, maskMove12), (EN.Certificate.SharedKeys.v03133, maskMove7), (EN.Certificate.SharedKeys.v03379, maskMove8)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 3), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-870621) 16777216, #[(⟨4, 15, 0, 2, #[0, 1, 0, 1]⟩, 1), (⟨4, 15, 0, 2, #[1, 1, 0, 1]⟩, -1), (⟨5, 31, 0, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 63, 0, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 207, 0, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 191, 0, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00355, maskMove0), (EN.Certificate.SharedKeys.v00916, maskMove13), (EN.Certificate.SharedKeys.v01491, maskMove2), (EN.Certificate.SharedKeys.v01564, maskMove14), (EN.Certificate.SharedKeys.v02316, maskMove4), (EN.Certificate.SharedKeys.v02444, maskMove10), (EN.Certificate.SharedKeys.v02831, maskMove6), (EN.Certificate.SharedKeys.v02948, maskMove12), (EN.Certificate.SharedKeys.v03379, maskMove8)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 3), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-12058971) 67108864, #[(⟨4, 15, 0, 2, #[0, 1, 0, 1]⟩, 1), (⟨4, 15, 0, 2, #[0, 1, 1, 1]⟩, -1), (⟨5, 59, 1, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 187, 0, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 191, 0, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00342, maskMove0), (EN.Certificate.SharedKeys.v01190, maskMove15), (EN.Certificate.SharedKeys.v01564, maskMove14), (EN.Certificate.SharedKeys.v02076, maskMove3), (EN.Certificate.SharedKeys.v02316, maskMove4), (EN.Certificate.SharedKeys.v02645, maskMove11), (EN.Certificate.SharedKeys.v02948, maskMove12), (EN.Certificate.SharedKeys.v03133, maskMove7), (EN.Certificate.SharedKeys.v03379, maskMove8)]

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
  replayPatternAt 3 ⟨185, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-889521) 67108864, #[(⟨5, 185, 0, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 185, 0, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 694, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01873, maskMove16), (EN.Certificate.SharedKeys.v05093, maskMove17), (EN.Certificate.SharedKeys.v06233, maskMove18), (EN.Certificate.SharedKeys.v07107, maskMove19), (EN.Certificate.SharedKeys.v08681, maskMove20), (EN.Certificate.SharedKeys.v08561, maskMove21), (EN.Certificate.SharedKeys.v09116, maskMove22), (EN.Certificate.SharedKeys.v11956, maskMove23), (EN.Certificate.SharedKeys.v12045, maskMove24), (EN.Certificate.SharedKeys.v09518, maskMove25), (EN.Certificate.SharedKeys.v12526, maskMove26), (EN.Certificate.SharedKeys.v09818, maskMove27), (EN.Certificate.SharedKeys.v12605, maskMove28), (EN.Certificate.SharedKeys.v12762, maskMove29), (EN.Certificate.SharedKeys.v12975, maskMove30), (EN.Certificate.SharedKeys.v13071, maskMove31), (EN.Certificate.SharedKeys.v13334, maskMove32)]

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
  replayPatternAt 3 ⟨185, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-989961) 33554432, #[(⟨5, 185, 0, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 185, 0, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 633, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1788, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5907, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01882, maskMove16), (EN.Certificate.SharedKeys.v04506, maskMove33), (EN.Certificate.SharedKeys.v06091, maskMove34), (EN.Certificate.SharedKeys.v06233, maskMove18), (EN.Certificate.SharedKeys.v08681, maskMove20), (EN.Certificate.SharedKeys.v06252, maskMove35), (EN.Certificate.SharedKeys.v08693, maskMove36), (EN.Certificate.SharedKeys.v09116, maskMove22), (EN.Certificate.SharedKeys.v12045, maskMove24), (EN.Certificate.SharedKeys.v12296, maskMove37), (EN.Certificate.SharedKeys.v12346, maskMove38), (EN.Certificate.SharedKeys.v12526, maskMove26), (EN.Certificate.SharedKeys.v12605, maskMove28), (EN.Certificate.SharedKeys.v12550, maskMove39), (EN.Certificate.SharedKeys.v12679, maskMove40), (EN.Certificate.SharedKeys.v12975, maskMove30), (EN.Certificate.SharedKeys.v13334, maskMove32)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-614279) 67108864, #[(⟨5, 185, 0, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 185, 0, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 663, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5873, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 926, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01877, maskMove16), (EN.Certificate.SharedKeys.v04761, maskMove41), (EN.Certificate.SharedKeys.v06091, maskMove34), (EN.Certificate.SharedKeys.v07107, maskMove19), (EN.Certificate.SharedKeys.v08681, maskMove20), (EN.Certificate.SharedKeys.v07137, maskMove42), (EN.Certificate.SharedKeys.v08693, maskMove36), (EN.Certificate.SharedKeys.v11956, maskMove23), (EN.Certificate.SharedKeys.v12045, maskMove24), (EN.Certificate.SharedKeys.v07230, maskMove43), (EN.Certificate.SharedKeys.v12346, maskMove38), (EN.Certificate.SharedKeys.v09818, maskMove27), (EN.Certificate.SharedKeys.v12605, maskMove28), (EN.Certificate.SharedKeys.v09912, maskMove44), (EN.Certificate.SharedKeys.v12679, maskMove40), (EN.Certificate.SharedKeys.v13071, maskMove31), (EN.Certificate.SharedKeys.v13334, maskMove32)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (679449) 67108864, #[(⟨5, 185, 0, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 185, 0, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 694, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1780, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1788, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5873, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5941, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01872, maskMove16), (EN.Certificate.SharedKeys.v05188, maskMove45), (EN.Certificate.SharedKeys.v06252, maskMove35), (EN.Certificate.SharedKeys.v07137, maskMove42), (EN.Certificate.SharedKeys.v08693, maskMove36), (EN.Certificate.SharedKeys.v08561, maskMove21), (EN.Certificate.SharedKeys.v09116, maskMove22), (EN.Certificate.SharedKeys.v11956, maskMove23), (EN.Certificate.SharedKeys.v12045, maskMove24), (EN.Certificate.SharedKeys.v09542, maskMove46), (EN.Certificate.SharedKeys.v12550, maskMove39), (EN.Certificate.SharedKeys.v09912, maskMove44), (EN.Certificate.SharedKeys.v12679, maskMove40), (EN.Certificate.SharedKeys.v12762, maskMove29), (EN.Certificate.SharedKeys.v12975, maskMove30), (EN.Certificate.SharedKeys.v13071, maskMove31), (EN.Certificate.SharedKeys.v13334, maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-334659) 67108864, #[(⟨5, 185, 0, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 185, 0, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 760, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5941, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01871, maskMove16), (EN.Certificate.SharedKeys.v06041, maskMove47), (EN.Certificate.SharedKeys.v12296, maskMove37), (EN.Certificate.SharedKeys.v07230, maskMove43), (EN.Certificate.SharedKeys.v12346, maskMove38), (EN.Certificate.SharedKeys.v09518, maskMove25), (EN.Certificate.SharedKeys.v12526, maskMove26), (EN.Certificate.SharedKeys.v09818, maskMove27), (EN.Certificate.SharedKeys.v12605, maskMove28), (EN.Certificate.SharedKeys.v09542, maskMove46), (EN.Certificate.SharedKeys.v12550, maskMove39), (EN.Certificate.SharedKeys.v09912, maskMove44), (EN.Certificate.SharedKeys.v12679, maskMove40), (EN.Certificate.SharedKeys.v12762, maskMove29), (EN.Certificate.SharedKeys.v12975, maskMove30), (EN.Certificate.SharedKeys.v13071, maskMove31), (EN.Certificate.SharedKeys.v13334, maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-9967) 4194304, #[(⟨5, 59, 0, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 59, 0, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 123, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 759, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 761, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1915, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 5, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 5, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01152, maskMove48), (EN.Certificate.SharedKeys.v03994, maskMove49), (EN.Certificate.SharedKeys.v04267, maskMove50), (EN.Certificate.SharedKeys.v05250, maskMove51), (EN.Certificate.SharedKeys.v05896, maskMove52), (EN.Certificate.SharedKeys.v06082, maskMove53), (EN.Certificate.SharedKeys.v06425, maskMove54), (EN.Certificate.SharedKeys.v08671, maskMove55), (EN.Certificate.SharedKeys.v08929, maskMove56), (EN.Certificate.SharedKeys.v05522, maskMove57), (EN.Certificate.SharedKeys.v06441, maskMove58), (EN.Certificate.SharedKeys.v08373, maskMove59), (EN.Certificate.SharedKeys.v08951, maskMove60), (EN.Certificate.SharedKeys.v09641, maskMove61), (EN.Certificate.SharedKeys.v10228, maskMove62), (EN.Certificate.SharedKeys.v10651, maskMove63), (EN.Certificate.SharedKeys.v10885, maskMove64)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (39561) 4194304, #[(⟨5, 59, 0, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 59, 0, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 694, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1749, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1883, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1915, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 5, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 5, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 5, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 5, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01143, maskMove48), (EN.Certificate.SharedKeys.v05092, maskMove65), (EN.Certificate.SharedKeys.v06091, maskMove66), (EN.Certificate.SharedKeys.v05522, maskMove57), (EN.Certificate.SharedKeys.v06441, maskMove58), (EN.Certificate.SharedKeys.v08255, maskMove67), (EN.Certificate.SharedKeys.v08693, maskMove68), (EN.Certificate.SharedKeys.v08373, maskMove59), (EN.Certificate.SharedKeys.v08951, maskMove60), (EN.Certificate.SharedKeys.v09515, maskMove69), (EN.Certificate.SharedKeys.v09626, maskMove70), (EN.Certificate.SharedKeys.v09641, maskMove61), (EN.Certificate.SharedKeys.v10228, maskMove62), (EN.Certificate.SharedKeys.v10367, maskMove71), (EN.Certificate.SharedKeys.v10636, maskMove72), (EN.Certificate.SharedKeys.v10651, maskMove63), (EN.Certificate.SharedKeys.v10885, maskMove64)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-98705) 16777216, #[(⟨5, 59, 0, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 59, 0, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 123, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 247, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 761, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 759, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1915, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 5, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 5, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01157, maskMove48), (EN.Certificate.SharedKeys.v03981, maskMove73), (EN.Certificate.SharedKeys.v04267, maskMove50), (EN.Certificate.SharedKeys.v05235, maskMove74), (EN.Certificate.SharedKeys.v05896, maskMove52), (EN.Certificate.SharedKeys.v05512, maskMove75), (EN.Certificate.SharedKeys.v06425, maskMove54), (EN.Certificate.SharedKeys.v08358, maskMove76), (EN.Certificate.SharedKeys.v08929, maskMove56), (EN.Certificate.SharedKeys.v06091, maskMove66), (EN.Certificate.SharedKeys.v06441, maskMove58), (EN.Certificate.SharedKeys.v08693, maskMove68), (EN.Certificate.SharedKeys.v08951, maskMove60), (EN.Certificate.SharedKeys.v09626, maskMove70), (EN.Certificate.SharedKeys.v10228, maskMove62), (EN.Certificate.SharedKeys.v10636, maskMove72), (EN.Certificate.SharedKeys.v10885, maskMove64)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (945887) 67108864, #[(⟨5, 59, 0, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 59, 0, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 691, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 695, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 759, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 5, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 5, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 5, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 5, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01148, maskMove48), (EN.Certificate.SharedKeys.v04915, maskMove77), (EN.Certificate.SharedKeys.v05235, maskMove74), (EN.Certificate.SharedKeys.v05250, maskMove51), (EN.Certificate.SharedKeys.v05896, maskMove52), (EN.Certificate.SharedKeys.v08240, maskMove78), (EN.Certificate.SharedKeys.v08358, maskMove76), (EN.Certificate.SharedKeys.v08671, maskMove55), (EN.Certificate.SharedKeys.v08929, maskMove56), (EN.Certificate.SharedKeys.v08255, maskMove67), (EN.Certificate.SharedKeys.v08693, maskMove68), (EN.Certificate.SharedKeys.v08373, maskMove59), (EN.Certificate.SharedKeys.v08951, maskMove60), (EN.Certificate.SharedKeys.v10367, maskMove71), (EN.Certificate.SharedKeys.v10636, maskMove72), (EN.Certificate.SharedKeys.v10651, maskMove63), (EN.Certificate.SharedKeys.v10885, maskMove64)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 1), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-1103045) 33554432, #[(⟨5, 59, 0, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 59, 0, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 694, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 761, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1883, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1915, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 5, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 5, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 5, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 5, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01145, maskMove48), (EN.Certificate.SharedKeys.v05081, maskMove79), (EN.Certificate.SharedKeys.v05512, maskMove75), (EN.Certificate.SharedKeys.v06082, maskMove53), (EN.Certificate.SharedKeys.v06425, maskMove54), (EN.Certificate.SharedKeys.v08240, maskMove78), (EN.Certificate.SharedKeys.v08358, maskMove76), (EN.Certificate.SharedKeys.v08671, maskMove55), (EN.Certificate.SharedKeys.v08929, maskMove56), (EN.Certificate.SharedKeys.v09515, maskMove69), (EN.Certificate.SharedKeys.v09626, maskMove70), (EN.Certificate.SharedKeys.v09641, maskMove61), (EN.Certificate.SharedKeys.v10228, maskMove62), (EN.Certificate.SharedKeys.v10367, maskMove71), (EN.Certificate.SharedKeys.v10636, maskMove72), (EN.Certificate.SharedKeys.v10651, maskMove63), (EN.Certificate.SharedKeys.v10885, maskMove64)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-2333777) 33554432, #[(⟨6, 694, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2422, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2937, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05093, maskMove80), (EN.Certificate.SharedKeys.v16285, maskMove81), (EN.Certificate.SharedKeys.v16937, maskMove82), (EN.Certificate.SharedKeys.v17035, maskMove83), (EN.Certificate.SharedKeys.v18516, maskMove84), (EN.Certificate.SharedKeys.v18130, maskMove85), (EN.Certificate.SharedKeys.v18868, maskMove86), (EN.Certificate.SharedKeys.v21961, maskMove87), (EN.Certificate.SharedKeys.v22582, maskMove88), (EN.Certificate.SharedKeys.v18220, maskMove89), (EN.Certificate.SharedKeys.v22185, maskMove90), (EN.Certificate.SharedKeys.v19058, maskMove91), (EN.Certificate.SharedKeys.v22759, maskMove92), (EN.Certificate.SharedKeys.v25673, maskMove93), (EN.Certificate.SharedKeys.v25881, maskMove94), (EN.Certificate.SharedKeys.v26032, maskMove95), (EN.Certificate.SharedKeys.v26791, maskMove96), (EN.Certificate.SharedKeys.v24148, maskMove97), (EN.Certificate.SharedKeys.v24215, maskMove98), (EN.Certificate.SharedKeys.v24715, maskMove99), (EN.Certificate.SharedKeys.v26431, maskMove100), (EN.Certificate.SharedKeys.v26501, maskMove101), (EN.Certificate.SharedKeys.v26611, maskMove102), (EN.Certificate.SharedKeys.v28114, maskMove103), (EN.Certificate.SharedKeys.v28238, maskMove104), (EN.Certificate.SharedKeys.v27423, maskMove105), (EN.Certificate.SharedKeys.v28293, maskMove106), (EN.Certificate.SharedKeys.v27731, maskMove107), (EN.Certificate.SharedKeys.v28415, maskMove108), (EN.Certificate.SharedKeys.v28515, maskMove109), (EN.Certificate.SharedKeys.v28636, maskMove110), (EN.Certificate.SharedKeys.v28757, maskMove111), (EN.Certificate.SharedKeys.v28901, maskMove112)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-53793) 1048576, #[(⟨6, 694, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2546, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6890, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05092, maskMove80), (EN.Certificate.SharedKeys.v16417, maskMove113), (EN.Certificate.SharedKeys.v16937, maskMove82), (EN.Certificate.SharedKeys.v18389, maskMove114), (EN.Certificate.SharedKeys.v18516, maskMove84), (EN.Certificate.SharedKeys.v18435, maskMove115), (EN.Certificate.SharedKeys.v18868, maskMove86), (EN.Certificate.SharedKeys.v22525, maskMove116), (EN.Certificate.SharedKeys.v22582, maskMove88), (EN.Certificate.SharedKeys.v22053, maskMove117), (EN.Certificate.SharedKeys.v22185, maskMove90), (EN.Certificate.SharedKeys.v22681, maskMove118), (EN.Certificate.SharedKeys.v22759, maskMove92), (EN.Certificate.SharedKeys.v25844, maskMove119), (EN.Certificate.SharedKeys.v25881, maskMove94), (EN.Certificate.SharedKeys.v26725, maskMove120), (EN.Certificate.SharedKeys.v26791, maskMove96), (EN.Certificate.SharedKeys.v22150, maskMove121), (EN.Certificate.SharedKeys.v24215, maskMove98), (EN.Certificate.SharedKeys.v25741, maskMove122), (EN.Certificate.SharedKeys.v26431, maskMove100), (EN.Certificate.SharedKeys.v26074, maskMove123), (EN.Certificate.SharedKeys.v26611, maskMove102), (EN.Certificate.SharedKeys.v28172, maskMove124), (EN.Certificate.SharedKeys.v28238, maskMove104), (EN.Certificate.SharedKeys.v28262, maskMove125), (EN.Certificate.SharedKeys.v28293, maskMove106), (EN.Certificate.SharedKeys.v28349, maskMove126), (EN.Certificate.SharedKeys.v28415, maskMove108), (EN.Certificate.SharedKeys.v28570, maskMove127), (EN.Certificate.SharedKeys.v28636, maskMove110), (EN.Certificate.SharedKeys.v28823, maskMove128), (EN.Certificate.SharedKeys.v28901, maskMove112)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04928
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04944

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
  source := 18774
  destination := 2859
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 18806
  destination := 2937
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 19798
  destination := 6890
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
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
  source := 543062
  destination := 7089
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 543094
  destination := 7093
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 544086
  destination := 39665
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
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
  source := 1067350
  destination := 42101
  witness := ⟨#[1, 3, 0, 6, 4, 2, 5], #[2, 0, 5, 1, 4, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1067382
  destination := 42221
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1068374
  destination := 43878
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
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
  source := 1591638
  destination := 44341
  witness := ⟨#[1, 5, 0, 6, 2, 4, 3], #[2, 0, 4, 6, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1591670
  destination := 44403
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1592662
  destination := 44470
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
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
  source := 133462
  destination := 6821
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 133494
  destination := 6830
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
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
  source := 134518
  destination := 7086
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 657750
  destination := 43814
  witness := ⟨#[0, 5, 2, 3, 1, 6, 4], #[0, 4, 2, 3, 6, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 657782
  destination := 43821
  witness := ⟨#[0, 5, 1, 4, 2, 6, 3], #[0, 2, 4, 6, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 658774
  destination := 43884
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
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
  source := 1182038
  destination := 43888
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1182070
  destination := 44008
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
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
  source := 1183094
  destination := 44010
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1706326
  destination := 44472
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1706358
  destination := 44473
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
  source := 1707382
  destination := 44475
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 526678
  destination := 6826
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 526710
  destination := 6841
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 527702
  destination := 39537
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 527734
  destination := 39541
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1575254
  destination := 44337
  witness := ⟨#[1, 5, 0, 6, 2, 4, 3], #[2, 0, 4, 6, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1575286
  destination := 44339
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1576278
  destination := 44466
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1576310
  destination := 44467
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1050966
  destination := 39524
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1050998
  destination := 41954
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1051990
  destination := 39540
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1052022
  destination := 41958
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 3
  source := 185
  destination := 185
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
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
  source := 2681
  destination := 762
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 2921
  destination := 923
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 2937
  destination := 1781
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 10857
  destination := 1780
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 10873
  destination := 1788
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 11113
  destination := 5873
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 11129
  destination := 5875
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 19049
  destination := 1881
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 19065
  destination := 5941
  witness := ⟨#[2, 1, 0, 5, 4, 3], #[2, 1, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 19305
  destination := 1885
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 19321
  destination := 5943
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 27241
  destination := 5948
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 27257
  destination := 5949
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 27497
  destination := 5950
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 27513
  destination := 5951
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 633
  destination := 633
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 889
  destination := 761
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 8825
  destination := 762
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 9081
  destination := 1781
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 17017
  destination := 5907
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 17273
  destination := 5911
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 25209
  destination := 5941
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 25465
  destination := 5943
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 873
  destination := 663
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 9065
  destination := 923
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 17257
  destination := 926
  witness := ⟨#[4, 0, 2, 3, 1, 5], #[1, 4, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 25449
  destination := 1885
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 8809
  destination := 694
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 25193
  destination := 1881
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 17001
  destination := 760
  witness := ⟨#[4, 1, 2, 3, 0, 5], #[4, 1, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 2422
  destination := 2422
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 3446
  destination := 2926
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 3414
  destination := 2546
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 1
  source := 7
  destination := 7
  witness := ⟨#[0, 1, 2], #[0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 2
  source := 43
  destination := 15
  witness := ⟨#[1, 2, 0, 3], #[2, 0, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 2
  source := 47
  destination := 31
  witness := ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 2
  source := 59
  destination := 31
  witness := ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (1672097) 67108864, #[(⟨6, 694, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2859, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2937, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6890, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05091, maskMove0), (EN.Certificate.SharedKeys.v16695, maskMove1), (EN.Certificate.SharedKeys.v17035, maskMove2), (EN.Certificate.SharedKeys.v18389, maskMove3), (EN.Certificate.SharedKeys.v18516, maskMove4), (EN.Certificate.SharedKeys.v21825, maskMove5), (EN.Certificate.SharedKeys.v21961, maskMove6), (EN.Certificate.SharedKeys.v22525, maskMove7), (EN.Certificate.SharedKeys.v22582, maskMove8), (EN.Certificate.SharedKeys.v18941, maskMove9), (EN.Certificate.SharedKeys.v19058, maskMove10), (EN.Certificate.SharedKeys.v22681, maskMove11), (EN.Certificate.SharedKeys.v22759, maskMove12), (EN.Certificate.SharedKeys.v25986, maskMove13), (EN.Certificate.SharedKeys.v26032, maskMove14), (EN.Certificate.SharedKeys.v26725, maskMove15), (EN.Certificate.SharedKeys.v26791, maskMove16), (EN.Certificate.SharedKeys.v24481, maskMove17), (EN.Certificate.SharedKeys.v24715, maskMove18), (EN.Certificate.SharedKeys.v25741, maskMove19), (EN.Certificate.SharedKeys.v26431, maskMove20), (EN.Certificate.SharedKeys.v28080, maskMove21), (EN.Certificate.SharedKeys.v28114, maskMove22), (EN.Certificate.SharedKeys.v28172, maskMove23), (EN.Certificate.SharedKeys.v28238, maskMove24), (EN.Certificate.SharedKeys.v27467, maskMove25), (EN.Certificate.SharedKeys.v27731, maskMove26), (EN.Certificate.SharedKeys.v28349, maskMove27), (EN.Certificate.SharedKeys.v28415, maskMove28), (EN.Certificate.SharedKeys.v28691, maskMove29), (EN.Certificate.SharedKeys.v28757, maskMove30), (EN.Certificate.SharedKeys.v28823, maskMove31), (EN.Certificate.SharedKeys.v28901, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-2161565) 67108864, #[(⟨6, 694, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6821, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05090, maskMove0), (EN.Certificate.SharedKeys.v17933, maskMove33), (EN.Certificate.SharedKeys.v18130, maskMove34), (EN.Certificate.SharedKeys.v18435, maskMove35), (EN.Certificate.SharedKeys.v18868, maskMove36), (EN.Certificate.SharedKeys.v21825, maskMove5), (EN.Certificate.SharedKeys.v21961, maskMove6), (EN.Certificate.SharedKeys.v22525, maskMove7), (EN.Certificate.SharedKeys.v22582, maskMove8), (EN.Certificate.SharedKeys.v25626, maskMove37), (EN.Certificate.SharedKeys.v25673, maskMove38), (EN.Certificate.SharedKeys.v25844, maskMove39), (EN.Certificate.SharedKeys.v25881, maskMove40), (EN.Certificate.SharedKeys.v25986, maskMove13), (EN.Certificate.SharedKeys.v26032, maskMove14), (EN.Certificate.SharedKeys.v26725, maskMove15), (EN.Certificate.SharedKeys.v26791, maskMove16), (EN.Certificate.SharedKeys.v25962, maskMove41), (EN.Certificate.SharedKeys.v26501, maskMove42), (EN.Certificate.SharedKeys.v26074, maskMove43), (EN.Certificate.SharedKeys.v26611, maskMove44), (EN.Certificate.SharedKeys.v28080, maskMove21), (EN.Certificate.SharedKeys.v28114, maskMove22), (EN.Certificate.SharedKeys.v28172, maskMove23), (EN.Certificate.SharedKeys.v28238, maskMove24), (EN.Certificate.SharedKeys.v28460, maskMove45), (EN.Certificate.SharedKeys.v28515, maskMove46), (EN.Certificate.SharedKeys.v28570, maskMove47), (EN.Certificate.SharedKeys.v28636, maskMove48), (EN.Certificate.SharedKeys.v28691, maskMove29), (EN.Certificate.SharedKeys.v28757, maskMove30), (EN.Certificate.SharedKeys.v28823, maskMove31), (EN.Certificate.SharedKeys.v28901, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex3 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-2274205) 67108864, #[(⟨6, 694, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6826, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05089, maskMove0), (EN.Certificate.SharedKeys.v17996, maskMove49), (EN.Certificate.SharedKeys.v18220, maskMove50), (EN.Certificate.SharedKeys.v22053, maskMove51), (EN.Certificate.SharedKeys.v22185, maskMove52), (EN.Certificate.SharedKeys.v18941, maskMove9), (EN.Certificate.SharedKeys.v19058, maskMove10), (EN.Certificate.SharedKeys.v22681, maskMove11), (EN.Certificate.SharedKeys.v22759, maskMove12), (EN.Certificate.SharedKeys.v25626, maskMove37), (EN.Certificate.SharedKeys.v25673, maskMove38), (EN.Certificate.SharedKeys.v25844, maskMove39), (EN.Certificate.SharedKeys.v25881, maskMove40), (EN.Certificate.SharedKeys.v25986, maskMove13), (EN.Certificate.SharedKeys.v26032, maskMove14), (EN.Certificate.SharedKeys.v26725, maskMove15), (EN.Certificate.SharedKeys.v26791, maskMove16), (EN.Certificate.SharedKeys.v27399, maskMove53), (EN.Certificate.SharedKeys.v27423, maskMove54), (EN.Certificate.SharedKeys.v28262, maskMove55), (EN.Certificate.SharedKeys.v28293, maskMove56), (EN.Certificate.SharedKeys.v27467, maskMove25), (EN.Certificate.SharedKeys.v27731, maskMove26), (EN.Certificate.SharedKeys.v28349, maskMove27), (EN.Certificate.SharedKeys.v28415, maskMove28), (EN.Certificate.SharedKeys.v28460, maskMove45), (EN.Certificate.SharedKeys.v28515, maskMove46), (EN.Certificate.SharedKeys.v28570, maskMove47), (EN.Certificate.SharedKeys.v28636, maskMove48), (EN.Certificate.SharedKeys.v28691, maskMove29), (EN.Certificate.SharedKeys.v28757, maskMove30), (EN.Certificate.SharedKeys.v28823, maskMove31), (EN.Certificate.SharedKeys.v28901, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex4 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (1296625) 67108864, #[(⟨6, 694, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39524, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05088, maskMove0), (EN.Certificate.SharedKeys.v21789, maskMove57), (EN.Certificate.SharedKeys.v24148, maskMove58), (EN.Certificate.SharedKeys.v22150, maskMove59), (EN.Certificate.SharedKeys.v24215, maskMove60), (EN.Certificate.SharedKeys.v24481, maskMove17), (EN.Certificate.SharedKeys.v24715, maskMove18), (EN.Certificate.SharedKeys.v25741, maskMove19), (EN.Certificate.SharedKeys.v26431, maskMove20), (EN.Certificate.SharedKeys.v25962, maskMove41), (EN.Certificate.SharedKeys.v26501, maskMove42), (EN.Certificate.SharedKeys.v26074, maskMove43), (EN.Certificate.SharedKeys.v26611, maskMove44), (EN.Certificate.SharedKeys.v28080, maskMove21), (EN.Certificate.SharedKeys.v28114, maskMove22), (EN.Certificate.SharedKeys.v28172, maskMove23), (EN.Certificate.SharedKeys.v28238, maskMove24), (EN.Certificate.SharedKeys.v27399, maskMove53), (EN.Certificate.SharedKeys.v27423, maskMove54), (EN.Certificate.SharedKeys.v28262, maskMove55), (EN.Certificate.SharedKeys.v28293, maskMove56), (EN.Certificate.SharedKeys.v27467, maskMove25), (EN.Certificate.SharedKeys.v27731, maskMove26), (EN.Certificate.SharedKeys.v28349, maskMove27), (EN.Certificate.SharedKeys.v28415, maskMove28), (EN.Certificate.SharedKeys.v28460, maskMove45), (EN.Certificate.SharedKeys.v28515, maskMove46), (EN.Certificate.SharedKeys.v28570, maskMove47), (EN.Certificate.SharedKeys.v28636, maskMove48), (EN.Certificate.SharedKeys.v28691, maskMove29), (EN.Certificate.SharedKeys.v28757, maskMove30), (EN.Certificate.SharedKeys.v28823, maskMove31), (EN.Certificate.SharedKeys.v28901, maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex5 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-1107085) 8388608, #[(⟨5, 185, 3, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 185, 3, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 694, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5875, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01926, maskMove61), (EN.Certificate.SharedKeys.v05100, maskMove62), (EN.Certificate.SharedKeys.v06310, maskMove63), (EN.Certificate.SharedKeys.v07127, maskMove64), (EN.Certificate.SharedKeys.v08772, maskMove65), (EN.Certificate.SharedKeys.v08587, maskMove66), (EN.Certificate.SharedKeys.v09140, maskMove67), (EN.Certificate.SharedKeys.v11973, maskMove68), (EN.Certificate.SharedKeys.v12075, maskMove69), (EN.Certificate.SharedKeys.v09533, maskMove70), (EN.Certificate.SharedKeys.v12544, maskMove71), (EN.Certificate.SharedKeys.v09853, maskMove72), (EN.Certificate.SharedKeys.v12644, maskMove73), (EN.Certificate.SharedKeys.v12776, maskMove74), (EN.Certificate.SharedKeys.v12994, maskMove75), (EN.Certificate.SharedKeys.v13085, maskMove76), (EN.Certificate.SharedKeys.v13353, maskMove77)]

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
  replayPatternAt 3 ⟨185, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-2696807) 33554432, #[(⟨5, 185, 3, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 185, 3, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 633, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1788, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5907, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5941, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01935, maskMove61), (EN.Certificate.SharedKeys.v04529, maskMove78), (EN.Certificate.SharedKeys.v06147, maskMove79), (EN.Certificate.SharedKeys.v06310, maskMove63), (EN.Certificate.SharedKeys.v08772, maskMove65), (EN.Certificate.SharedKeys.v06329, maskMove80), (EN.Certificate.SharedKeys.v08784, maskMove81), (EN.Certificate.SharedKeys.v09140, maskMove67), (EN.Certificate.SharedKeys.v12075, maskMove69), (EN.Certificate.SharedKeys.v12311, maskMove82), (EN.Certificate.SharedKeys.v12370, maskMove83), (EN.Certificate.SharedKeys.v12544, maskMove71), (EN.Certificate.SharedKeys.v12644, maskMove73), (EN.Certificate.SharedKeys.v12583, maskMove84), (EN.Certificate.SharedKeys.v12729, maskMove85), (EN.Certificate.SharedKeys.v12994, maskMove75), (EN.Certificate.SharedKeys.v13353, maskMove77)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-25413) 262144, #[(⟨5, 185, 3, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 185, 3, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 663, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5873, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 926, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01930, maskMove61), (EN.Certificate.SharedKeys.v04806, maskMove86), (EN.Certificate.SharedKeys.v06147, maskMove79), (EN.Certificate.SharedKeys.v07127, maskMove64), (EN.Certificate.SharedKeys.v08772, maskMove65), (EN.Certificate.SharedKeys.v07184, maskMove87), (EN.Certificate.SharedKeys.v08784, maskMove81), (EN.Certificate.SharedKeys.v11973, maskMove68), (EN.Certificate.SharedKeys.v12075, maskMove69), (EN.Certificate.SharedKeys.v07237, maskMove88), (EN.Certificate.SharedKeys.v12370, maskMove83), (EN.Certificate.SharedKeys.v09853, maskMove72), (EN.Certificate.SharedKeys.v12644, maskMove73), (EN.Certificate.SharedKeys.v09975, maskMove89), (EN.Certificate.SharedKeys.v12729, maskMove85), (EN.Certificate.SharedKeys.v13085, maskMove76), (EN.Certificate.SharedKeys.v13353, maskMove77)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-5659371) 16777216, #[(⟨5, 185, 3, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 185, 3, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 694, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1780, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1788, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5873, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5941, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01925, maskMove61), (EN.Certificate.SharedKeys.v05202, maskMove90), (EN.Certificate.SharedKeys.v06329, maskMove80), (EN.Certificate.SharedKeys.v07184, maskMove87), (EN.Certificate.SharedKeys.v08784, maskMove81), (EN.Certificate.SharedKeys.v08587, maskMove66), (EN.Certificate.SharedKeys.v09140, maskMove67), (EN.Certificate.SharedKeys.v11973, maskMove68), (EN.Certificate.SharedKeys.v12075, maskMove69), (EN.Certificate.SharedKeys.v09594, maskMove91), (EN.Certificate.SharedKeys.v12583, maskMove84), (EN.Certificate.SharedKeys.v09975, maskMove89), (EN.Certificate.SharedKeys.v12729, maskMove85), (EN.Certificate.SharedKeys.v12776, maskMove74), (EN.Certificate.SharedKeys.v12994, maskMove75), (EN.Certificate.SharedKeys.v13085, maskMove76), (EN.Certificate.SharedKeys.v13353, maskMove77)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-114285) 2097152, #[(⟨5, 185, 3, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 185, 3, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 760, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5941, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5941, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01924, maskMove61), (EN.Certificate.SharedKeys.v05984, maskMove92), (EN.Certificate.SharedKeys.v12311, maskMove82), (EN.Certificate.SharedKeys.v07237, maskMove88), (EN.Certificate.SharedKeys.v12370, maskMove83), (EN.Certificate.SharedKeys.v09533, maskMove70), (EN.Certificate.SharedKeys.v12544, maskMove71), (EN.Certificate.SharedKeys.v09853, maskMove72), (EN.Certificate.SharedKeys.v12644, maskMove73), (EN.Certificate.SharedKeys.v09594, maskMove91), (EN.Certificate.SharedKeys.v12583, maskMove84), (EN.Certificate.SharedKeys.v09975, maskMove89), (EN.Certificate.SharedKeys.v12729, maskMove85), (EN.Certificate.SharedKeys.v12776, maskMove74), (EN.Certificate.SharedKeys.v12994, maskMove75), (EN.Certificate.SharedKeys.v13085, maskMove76), (EN.Certificate.SharedKeys.v13353, maskMove77)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-4061483) 67108864, #[(⟨6, 694, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2422, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2937, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05100, maskMove0), (EN.Certificate.SharedKeys.v16286, maskMove93), (EN.Certificate.SharedKeys.v16939, maskMove94), (EN.Certificate.SharedKeys.v17037, maskMove2), (EN.Certificate.SharedKeys.v18518, maskMove4), (EN.Certificate.SharedKeys.v18131, maskMove34), (EN.Certificate.SharedKeys.v18870, maskMove36), (EN.Certificate.SharedKeys.v21962, maskMove6), (EN.Certificate.SharedKeys.v22584, maskMove8), (EN.Certificate.SharedKeys.v18222, maskMove50), (EN.Certificate.SharedKeys.v22188, maskMove52), (EN.Certificate.SharedKeys.v19061, maskMove10), (EN.Certificate.SharedKeys.v22763, maskMove12), (EN.Certificate.SharedKeys.v25675, maskMove38), (EN.Certificate.SharedKeys.v25882, maskMove40), (EN.Certificate.SharedKeys.v26036, maskMove14), (EN.Certificate.SharedKeys.v26792, maskMove16), (EN.Certificate.SharedKeys.v24154, maskMove58), (EN.Certificate.SharedKeys.v24222, maskMove60), (EN.Certificate.SharedKeys.v24718, maskMove18), (EN.Certificate.SharedKeys.v26439, maskMove20), (EN.Certificate.SharedKeys.v26509, maskMove42), (EN.Certificate.SharedKeys.v26619, maskMove44), (EN.Certificate.SharedKeys.v28115, maskMove22), (EN.Certificate.SharedKeys.v28239, maskMove24), (EN.Certificate.SharedKeys.v27427, maskMove54), (EN.Certificate.SharedKeys.v28295, maskMove56), (EN.Certificate.SharedKeys.v27735, maskMove26), (EN.Certificate.SharedKeys.v28416, maskMove28), (EN.Certificate.SharedKeys.v28516, maskMove46), (EN.Certificate.SharedKeys.v28637, maskMove48), (EN.Certificate.SharedKeys.v28758, maskMove30), (EN.Certificate.SharedKeys.v28902, maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-3587729) 67108864, #[(⟨6, 694, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2546, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6890, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05099, maskMove0), (EN.Certificate.SharedKeys.v16423, maskMove95), (EN.Certificate.SharedKeys.v16939, maskMove94), (EN.Certificate.SharedKeys.v18391, maskMove3), (EN.Certificate.SharedKeys.v18518, maskMove4), (EN.Certificate.SharedKeys.v18448, maskMove35), (EN.Certificate.SharedKeys.v18870, maskMove36), (EN.Certificate.SharedKeys.v22527, maskMove7), (EN.Certificate.SharedKeys.v22584, maskMove8), (EN.Certificate.SharedKeys.v22055, maskMove51), (EN.Certificate.SharedKeys.v22188, maskMove52), (EN.Certificate.SharedKeys.v22684, maskMove11), (EN.Certificate.SharedKeys.v22763, maskMove12), (EN.Certificate.SharedKeys.v25845, maskMove39), (EN.Certificate.SharedKeys.v25882, maskMove40), (EN.Certificate.SharedKeys.v26726, maskMove15), (EN.Certificate.SharedKeys.v26792, maskMove16), (EN.Certificate.SharedKeys.v22163, maskMove59), (EN.Certificate.SharedKeys.v24222, maskMove60), (EN.Certificate.SharedKeys.v25756, maskMove19), (EN.Certificate.SharedKeys.v26439, maskMove20), (EN.Certificate.SharedKeys.v26081, maskMove43), (EN.Certificate.SharedKeys.v26619, maskMove44), (EN.Certificate.SharedKeys.v28173, maskMove23), (EN.Certificate.SharedKeys.v28239, maskMove24), (EN.Certificate.SharedKeys.v28264, maskMove55), (EN.Certificate.SharedKeys.v28295, maskMove56), (EN.Certificate.SharedKeys.v28350, maskMove27), (EN.Certificate.SharedKeys.v28416, maskMove28), (EN.Certificate.SharedKeys.v28571, maskMove47), (EN.Certificate.SharedKeys.v28637, maskMove48), (EN.Certificate.SharedKeys.v28824, maskMove31), (EN.Certificate.SharedKeys.v28902, maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (2124767) 67108864, #[(⟨6, 694, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2859, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2937, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6890, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05098, maskMove0), (EN.Certificate.SharedKeys.v16700, maskMove1), (EN.Certificate.SharedKeys.v17037, maskMove2), (EN.Certificate.SharedKeys.v18391, maskMove3), (EN.Certificate.SharedKeys.v18518, maskMove4), (EN.Certificate.SharedKeys.v21826, maskMove5), (EN.Certificate.SharedKeys.v21962, maskMove6), (EN.Certificate.SharedKeys.v22527, maskMove7), (EN.Certificate.SharedKeys.v22584, maskMove8), (EN.Certificate.SharedKeys.v18943, maskMove9), (EN.Certificate.SharedKeys.v19061, maskMove10), (EN.Certificate.SharedKeys.v22684, maskMove11), (EN.Certificate.SharedKeys.v22763, maskMove12), (EN.Certificate.SharedKeys.v25990, maskMove13), (EN.Certificate.SharedKeys.v26036, maskMove14), (EN.Certificate.SharedKeys.v26726, maskMove15), (EN.Certificate.SharedKeys.v26792, maskMove16), (EN.Certificate.SharedKeys.v24487, maskMove17), (EN.Certificate.SharedKeys.v24718, maskMove18), (EN.Certificate.SharedKeys.v25756, maskMove19), (EN.Certificate.SharedKeys.v26439, maskMove20), (EN.Certificate.SharedKeys.v28081, maskMove21), (EN.Certificate.SharedKeys.v28115, maskMove22), (EN.Certificate.SharedKeys.v28173, maskMove23), (EN.Certificate.SharedKeys.v28239, maskMove24), (EN.Certificate.SharedKeys.v27472, maskMove25), (EN.Certificate.SharedKeys.v27735, maskMove26), (EN.Certificate.SharedKeys.v28350, maskMove27), (EN.Certificate.SharedKeys.v28416, maskMove28), (EN.Certificate.SharedKeys.v28692, maskMove29), (EN.Certificate.SharedKeys.v28758, maskMove30), (EN.Certificate.SharedKeys.v28824, maskMove31), (EN.Certificate.SharedKeys.v28902, maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (554207) 33554432, #[(⟨6, 694, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6821, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05097, maskMove0), (EN.Certificate.SharedKeys.v17934, maskMove33), (EN.Certificate.SharedKeys.v18131, maskMove34), (EN.Certificate.SharedKeys.v18448, maskMove35), (EN.Certificate.SharedKeys.v18870, maskMove36), (EN.Certificate.SharedKeys.v21826, maskMove5), (EN.Certificate.SharedKeys.v21962, maskMove6), (EN.Certificate.SharedKeys.v22527, maskMove7), (EN.Certificate.SharedKeys.v22584, maskMove8), (EN.Certificate.SharedKeys.v25624, maskMove37), (EN.Certificate.SharedKeys.v25675, maskMove38), (EN.Certificate.SharedKeys.v25845, maskMove39), (EN.Certificate.SharedKeys.v25882, maskMove40), (EN.Certificate.SharedKeys.v25990, maskMove13), (EN.Certificate.SharedKeys.v26036, maskMove14), (EN.Certificate.SharedKeys.v26726, maskMove15), (EN.Certificate.SharedKeys.v26792, maskMove16), (EN.Certificate.SharedKeys.v25967, maskMove41), (EN.Certificate.SharedKeys.v26509, maskMove42), (EN.Certificate.SharedKeys.v26081, maskMove43), (EN.Certificate.SharedKeys.v26619, maskMove44), (EN.Certificate.SharedKeys.v28081, maskMove21), (EN.Certificate.SharedKeys.v28115, maskMove22), (EN.Certificate.SharedKeys.v28173, maskMove23), (EN.Certificate.SharedKeys.v28239, maskMove24), (EN.Certificate.SharedKeys.v28461, maskMove45), (EN.Certificate.SharedKeys.v28516, maskMove46), (EN.Certificate.SharedKeys.v28571, maskMove47), (EN.Certificate.SharedKeys.v28637, maskMove48), (EN.Certificate.SharedKeys.v28692, maskMove29), (EN.Certificate.SharedKeys.v28758, maskMove30), (EN.Certificate.SharedKeys.v28824, maskMove31), (EN.Certificate.SharedKeys.v28902, maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex3 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-146529) 67108864, #[(⟨6, 694, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6826, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05096, maskMove0), (EN.Certificate.SharedKeys.v17994, maskMove49), (EN.Certificate.SharedKeys.v18222, maskMove50), (EN.Certificate.SharedKeys.v22055, maskMove51), (EN.Certificate.SharedKeys.v22188, maskMove52), (EN.Certificate.SharedKeys.v18943, maskMove9), (EN.Certificate.SharedKeys.v19061, maskMove10), (EN.Certificate.SharedKeys.v22684, maskMove11), (EN.Certificate.SharedKeys.v22763, maskMove12), (EN.Certificate.SharedKeys.v25624, maskMove37), (EN.Certificate.SharedKeys.v25675, maskMove38), (EN.Certificate.SharedKeys.v25845, maskMove39), (EN.Certificate.SharedKeys.v25882, maskMove40), (EN.Certificate.SharedKeys.v25990, maskMove13), (EN.Certificate.SharedKeys.v26036, maskMove14), (EN.Certificate.SharedKeys.v26726, maskMove15), (EN.Certificate.SharedKeys.v26792, maskMove16), (EN.Certificate.SharedKeys.v27402, maskMove53), (EN.Certificate.SharedKeys.v27427, maskMove54), (EN.Certificate.SharedKeys.v28264, maskMove55), (EN.Certificate.SharedKeys.v28295, maskMove56), (EN.Certificate.SharedKeys.v27472, maskMove25), (EN.Certificate.SharedKeys.v27735, maskMove26), (EN.Certificate.SharedKeys.v28350, maskMove27), (EN.Certificate.SharedKeys.v28416, maskMove28), (EN.Certificate.SharedKeys.v28461, maskMove45), (EN.Certificate.SharedKeys.v28516, maskMove46), (EN.Certificate.SharedKeys.v28571, maskMove47), (EN.Certificate.SharedKeys.v28637, maskMove48), (EN.Certificate.SharedKeys.v28692, maskMove29), (EN.Certificate.SharedKeys.v28758, maskMove30), (EN.Certificate.SharedKeys.v28824, maskMove31), (EN.Certificate.SharedKeys.v28902, maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex4 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (2917905) 67108864, #[(⟨6, 694, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39524, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05095, maskMove0), (EN.Certificate.SharedKeys.v21794, maskMove57), (EN.Certificate.SharedKeys.v24154, maskMove58), (EN.Certificate.SharedKeys.v22163, maskMove59), (EN.Certificate.SharedKeys.v24222, maskMove60), (EN.Certificate.SharedKeys.v24487, maskMove17), (EN.Certificate.SharedKeys.v24718, maskMove18), (EN.Certificate.SharedKeys.v25756, maskMove19), (EN.Certificate.SharedKeys.v26439, maskMove20), (EN.Certificate.SharedKeys.v25967, maskMove41), (EN.Certificate.SharedKeys.v26509, maskMove42), (EN.Certificate.SharedKeys.v26081, maskMove43), (EN.Certificate.SharedKeys.v26619, maskMove44), (EN.Certificate.SharedKeys.v28081, maskMove21), (EN.Certificate.SharedKeys.v28115, maskMove22), (EN.Certificate.SharedKeys.v28173, maskMove23), (EN.Certificate.SharedKeys.v28239, maskMove24), (EN.Certificate.SharedKeys.v27402, maskMove53), (EN.Certificate.SharedKeys.v27427, maskMove54), (EN.Certificate.SharedKeys.v28264, maskMove55), (EN.Certificate.SharedKeys.v28295, maskMove56), (EN.Certificate.SharedKeys.v27472, maskMove25), (EN.Certificate.SharedKeys.v27735, maskMove26), (EN.Certificate.SharedKeys.v28350, maskMove27), (EN.Certificate.SharedKeys.v28416, maskMove28), (EN.Certificate.SharedKeys.v28461, maskMove45), (EN.Certificate.SharedKeys.v28516, maskMove46), (EN.Certificate.SharedKeys.v28571, maskMove47), (EN.Certificate.SharedKeys.v28637, maskMove48), (EN.Certificate.SharedKeys.v28692, maskMove29), (EN.Certificate.SharedKeys.v28758, maskMove30), (EN.Certificate.SharedKeys.v28824, maskMove31), (EN.Certificate.SharedKeys.v28902, maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex5 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 2), #[1, 0, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-1055513) 67108864, #[(⟨3, 7, 0, 1, #[1, 0, 1]⟩, 1), (⟨3, 7, 0, 1, #[1, 0, 2]⟩, -1), (⟨4, 15, 0, 3, #[1, 1, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[1, 1, 0, 0]⟩, -1), (⟨4, 31, 1, 3, #[0, 1, 1, 0]⟩, -1), (⟨4, 63, 0, 1, #[1, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00102, maskMove96), (EN.Certificate.SharedKeys.v00389, maskMove97), (EN.Certificate.SharedKeys.v00566, maskMove98), (EN.Certificate.SharedKeys.v00647, maskMove99), (EN.Certificate.SharedKeys.v00709, maskMove100)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04944
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04960

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 1
  source := 7
  destination := 7
  witness := ⟨#[0, 1, 2], #[0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 2
  source := 47
  destination := 31
  witness := ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 2
  source := 27
  destination := 15
  witness := ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 2
  source := 59
  destination := 31
  witness := ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 3
  source := 279
  destination := 59
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 3
  source := 287
  destination := 63
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 3
  source := 343
  destination := 187
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 3
  source := 351
  destination := 191
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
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
  source := 855
  destination := 254
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 3
  source := 863
  destination := 255
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 3
  source := 535
  destination := 185
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 3
  source := 543
  destination := 207
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 3
  source := 599
  destination := 221
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 3
  source := 607
  destination := 223
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 3
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 3
  source := 95
  destination := 63
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 3
  source := 87
  destination := 59
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 3
  source := 185
  destination := 185
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 8809
  destination := 694
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 8825
  destination := 762
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 9065
  destination := 923
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 9081
  destination := 1781
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 10857
  destination := 1780
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 10873
  destination := 1788
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 11113
  destination := 5873
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 11129
  destination := 5875
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 4
  source := 25193
  destination := 1881
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 4
  source := 25209
  destination := 5941
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 4
  source := 25449
  destination := 1885
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 4
  source := 25465
  destination := 5943
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 4
  source := 27241
  destination := 5948
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 4
  source := 27257
  destination := 5949
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 4
  source := 27497
  destination := 5950
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 4
  source := 27513
  destination := 5951
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 4
  source := 633
  destination := 633
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 4
  source := 889
  destination := 761
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 4
  source := 2681
  destination := 762
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 4
  source := 2937
  destination := 1781
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 4
  source := 17017
  destination := 5907
  witness := ⟨#[2, 0, 1, 5, 3, 4], #[1, 2, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 4
  source := 17273
  destination := 5911
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 4
  source := 19065
  destination := 5941
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 4
  source := 19321
  destination := 5943
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 4
  source := 873
  destination := 663
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 4
  source := 2921
  destination := 923
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 4
  source := 17257
  destination := 926
  witness := ⟨#[4, 0, 2, 3, 1, 5], #[1, 4, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 4
  source := 19305
  destination := 1885
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 4
  source := 2665
  destination := 694
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 4
  source := 19049
  destination := 1881
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 4
  source := 17001
  destination := 760
  witness := ⟨#[4, 1, 2, 3, 0, 5], #[4, 1, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 3
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 3
  source := 543
  destination := 207
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 3
  source := 799
  destination := 223
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 3
  source := 87
  destination := 59
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 3
  source := 599
  destination := 221
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 3
  source := 59
  destination := 59
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 363
  destination := 123
  witness := ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 379
  destination := 247
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 2411
  destination := 695
  witness := ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 2427
  destination := 759
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 8555
  destination := 761
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 8571
  destination := 763
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 10603
  destination := 1781
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 10619
  destination := 1783
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 16747
  destination := 701
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 16763
  destination := 763
  witness := ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 18795
  destination := 1751
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 18811
  destination := 1783
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 24939
  destination := 1883
  witness := ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 24955
  destination := 1915
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 26987
  destination := 1917
  witness := ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 27003
  destination := 1919
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 2), #[1, 0, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-5580175) 67108864, #[(⟨3, 7, 0, 1, #[1, 0, 1]⟩, 1), (⟨3, 7, 0, 1, #[2, 0, 1]⟩, -1), (⟨4, 15, 0, 1, #[1, 0, 1, 0]⟩, -1), (⟨4, 31, 0, 1, #[1, 1, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[1, 0, 1, 0]⟩, -1), (⟨4, 63, 0, 1, #[1, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00107, maskMove0), (EN.Certificate.SharedKeys.v00320, maskMove1), (EN.Certificate.SharedKeys.v00563, maskMove2), (EN.Certificate.SharedKeys.v00566, maskMove3), (EN.Certificate.SharedKeys.v00709, maskMove4)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 2), #[1, 0, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-3247937) 33554432, #[(⟨3, 7, 0, 1, #[1, 0, 1]⟩, 1), (⟨3, 7, 0, 1, #[1, 1, 1]⟩, -1), (⟨4, 15, 0, 3, #[0, 1, 1, 0]⟩, -1), (⟨4, 31, 1, 3, #[0, 1, 1, 0]⟩, -1), (⟨4, 31, 0, 1, #[1, 0, 1, 0]⟩, -1), (⟨4, 63, 0, 1, #[1, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00104, maskMove0), (EN.Certificate.SharedKeys.v00376, maskMove5), (EN.Certificate.SharedKeys.v00563, maskMove2), (EN.Certificate.SharedKeys.v00647, maskMove6), (EN.Certificate.SharedKeys.v00709, maskMove4)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 2), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-592803) 67108864, #[(⟨4, 15, 0, 1, #[0, 0, 1, 1]⟩, 1), (⟨4, 15, 0, 1, #[0, 0, 2, 1]⟩, -1), (⟨5, 59, 0, 1, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 221, 0, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 63, 0, 1, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 187, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 254, 1, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 191, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 255, 1, 2, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00312, maskMove1), (EN.Certificate.SharedKeys.v01131, maskMove7), (EN.Certificate.SharedKeys.v01473, maskMove8), (EN.Certificate.SharedKeys.v02056, maskMove9), (EN.Certificate.SharedKeys.v02299, maskMove10), (EN.Certificate.SharedKeys.v02598, maskMove11), (EN.Certificate.SharedKeys.v02852, maskMove12), (EN.Certificate.SharedKeys.v03114, maskMove13), (EN.Certificate.SharedKeys.v03360, maskMove14)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 2), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-1162841) 33554432, #[(⟨4, 15, 0, 1, #[0, 0, 1, 1]⟩, 1), (⟨4, 15, 0, 1, #[0, 0, 1, 2]⟩, -1), (⟨5, 185, 4, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 0, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 207, 0, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 0, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 221, 0, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 254, 1, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 0, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 255, 1, 2, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00310, maskMove1), (EN.Certificate.SharedKeys.v01988, maskMove15), (EN.Certificate.SharedKeys.v02453, maskMove16), (EN.Certificate.SharedKeys.v02590, maskMove17), (EN.Certificate.SharedKeys.v02844, maskMove18), (EN.Certificate.SharedKeys.v02598, maskMove11), (EN.Certificate.SharedKeys.v02852, maskMove12), (EN.Certificate.SharedKeys.v03114, maskMove13), (EN.Certificate.SharedKeys.v03360, maskMove14)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 2), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (35671) 67108864, #[(⟨4, 15, 0, 1, #[0, 0, 1, 1]⟩, 1), (⟨4, 15, 0, 1, #[1, 0, 1, 1]⟩, -1), (⟨5, 31, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 63, 0, 1, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 207, 0, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 0, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 63, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 191, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 223, 0, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 255, 1, 2, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00321, maskMove1), (EN.Certificate.SharedKeys.v00897, maskMove19), (EN.Certificate.SharedKeys.v01469, maskMove20), (EN.Certificate.SharedKeys.v01473, maskMove8), (EN.Certificate.SharedKeys.v02299, maskMove10), (EN.Certificate.SharedKeys.v02453, maskMove16), (EN.Certificate.SharedKeys.v02844, maskMove18), (EN.Certificate.SharedKeys.v02852, maskMove12), (EN.Certificate.SharedKeys.v03360, maskMove14)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 2), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-608321) 16777216, #[(⟨4, 15, 0, 1, #[0, 0, 1, 1]⟩, 1), (⟨4, 15, 0, 1, #[0, 1, 1, 1]⟩, -1), (⟨5, 59, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 187, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 221, 0, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 254, 1, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 63, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 191, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 223, 0, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 255, 1, 2, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00315, maskMove1), (EN.Certificate.SharedKeys.v01127, maskMove21), (EN.Certificate.SharedKeys.v01469, maskMove20), (EN.Certificate.SharedKeys.v02056, maskMove9), (EN.Certificate.SharedKeys.v02299, maskMove10), (EN.Certificate.SharedKeys.v02590, maskMove17), (EN.Certificate.SharedKeys.v02844, maskMove18), (EN.Certificate.SharedKeys.v03114, maskMove13), (EN.Certificate.SharedKeys.v03360, maskMove14)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨185, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (625787) 33554432, #[(⟨5, 185, 4, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 185, 4, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 694, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1780, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1788, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5873, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5950, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01980, maskMove22), (EN.Certificate.SharedKeys.v05107, maskMove23), (EN.Certificate.SharedKeys.v06359, maskMove24), (EN.Certificate.SharedKeys.v07114, maskMove25), (EN.Certificate.SharedKeys.v08821, maskMove26), (EN.Certificate.SharedKeys.v08634, maskMove27), (EN.Certificate.SharedKeys.v09171, maskMove28), (EN.Certificate.SharedKeys.v11991, maskMove29), (EN.Certificate.SharedKeys.v12110, maskMove30), (EN.Certificate.SharedKeys.v09525, maskMove31), (EN.Certificate.SharedKeys.v12533, maskMove32), (EN.Certificate.SharedKeys.v09825, maskMove33), (EN.Certificate.SharedKeys.v12612, maskMove34), (EN.Certificate.SharedKeys.v12755, maskMove35), (EN.Certificate.SharedKeys.v13013, maskMove36), (EN.Certificate.SharedKeys.v13064, maskMove37), (EN.Certificate.SharedKeys.v13372, maskMove38)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨185, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (67847) 33554432, #[(⟨5, 185, 4, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 185, 4, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 633, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1788, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5907, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5941, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01988, maskMove22), (EN.Certificate.SharedKeys.v04546, maskMove39), (EN.Certificate.SharedKeys.v06172, maskMove40), (EN.Certificate.SharedKeys.v06357, maskMove41), (EN.Certificate.SharedKeys.v08819, maskMove42), (EN.Certificate.SharedKeys.v06359, maskMove24), (EN.Certificate.SharedKeys.v08821, maskMove26), (EN.Certificate.SharedKeys.v09171, maskMove28), (EN.Certificate.SharedKeys.v12110, maskMove30), (EN.Certificate.SharedKeys.v12299, maskMove43), (EN.Certificate.SharedKeys.v12349, maskMove44), (EN.Certificate.SharedKeys.v12529, maskMove45), (EN.Certificate.SharedKeys.v12608, maskMove46), (EN.Certificate.SharedKeys.v12533, maskMove32), (EN.Certificate.SharedKeys.v12612, maskMove34), (EN.Certificate.SharedKeys.v13013, maskMove36), (EN.Certificate.SharedKeys.v13372, maskMove38)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨185, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (1119809) 67108864, #[(⟨5, 185, 4, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 185, 4, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 663, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 923, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5873, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 926, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01984, maskMove22), (EN.Certificate.SharedKeys.v04792, maskMove47), (EN.Certificate.SharedKeys.v06172, maskMove40), (EN.Certificate.SharedKeys.v07111, maskMove48), (EN.Certificate.SharedKeys.v08819, maskMove42), (EN.Certificate.SharedKeys.v07114, maskMove25), (EN.Certificate.SharedKeys.v08821, maskMove26), (EN.Certificate.SharedKeys.v11991, maskMove29), (EN.Certificate.SharedKeys.v12110, maskMove30), (EN.Certificate.SharedKeys.v07223, maskMove49), (EN.Certificate.SharedKeys.v12349, maskMove44), (EN.Certificate.SharedKeys.v09821, maskMove50), (EN.Certificate.SharedKeys.v12608, maskMove46), (EN.Certificate.SharedKeys.v09825, maskMove33), (EN.Certificate.SharedKeys.v12612, maskMove34), (EN.Certificate.SharedKeys.v13064, maskMove37), (EN.Certificate.SharedKeys.v13372, maskMove38)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨185, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-8989699) 33554432, #[(⟨5, 185, 4, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 185, 4, 5, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 694, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1780, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1788, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5873, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01981, maskMove22), (EN.Certificate.SharedKeys.v05104, maskMove51), (EN.Certificate.SharedKeys.v06357, maskMove41), (EN.Certificate.SharedKeys.v07111, maskMove48), (EN.Certificate.SharedKeys.v08819, maskMove42), (EN.Certificate.SharedKeys.v08634, maskMove27), (EN.Certificate.SharedKeys.v09171, maskMove28), (EN.Certificate.SharedKeys.v11991, maskMove29), (EN.Certificate.SharedKeys.v12110, maskMove30), (EN.Certificate.SharedKeys.v09521, maskMove52), (EN.Certificate.SharedKeys.v12529, maskMove45), (EN.Certificate.SharedKeys.v09821, maskMove50), (EN.Certificate.SharedKeys.v12608, maskMove46), (EN.Certificate.SharedKeys.v12755, maskMove35), (EN.Certificate.SharedKeys.v13013, maskMove36), (EN.Certificate.SharedKeys.v13064, maskMove37), (EN.Certificate.SharedKeys.v13372, maskMove38)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨185, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-235009) 33554432, #[(⟨5, 185, 4, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 185, 4, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 760, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5941, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01979, maskMove22), (EN.Certificate.SharedKeys.v06034, maskMove53), (EN.Certificate.SharedKeys.v12299, maskMove43), (EN.Certificate.SharedKeys.v07223, maskMove49), (EN.Certificate.SharedKeys.v12349, maskMove44), (EN.Certificate.SharedKeys.v09521, maskMove52), (EN.Certificate.SharedKeys.v12529, maskMove45), (EN.Certificate.SharedKeys.v09821, maskMove50), (EN.Certificate.SharedKeys.v12608, maskMove46), (EN.Certificate.SharedKeys.v09525, maskMove31), (EN.Certificate.SharedKeys.v12533, maskMove32), (EN.Certificate.SharedKeys.v09825, maskMove33), (EN.Certificate.SharedKeys.v12612, maskMove34), (EN.Certificate.SharedKeys.v12755, maskMove35), (EN.Certificate.SharedKeys.v13013, maskMove36), (EN.Certificate.SharedKeys.v13064, maskMove37), (EN.Certificate.SharedKeys.v13372, maskMove38)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-792597) 67108864, #[(⟨4, 15, 0, 3, #[0, 1, 0, 0]⟩, 1), (⟨4, 15, 0, 3, #[1, 1, 0, 0]⟩, -1), (⟨5, 31, 0, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00389, maskMove1), (EN.Certificate.SharedKeys.v00932, maskMove54), (EN.Certificate.SharedKeys.v01509, maskMove20), (EN.Certificate.SharedKeys.v01584, maskMove8), (EN.Certificate.SharedKeys.v02334, maskMove10), (EN.Certificate.SharedKeys.v02468, maskMove55), (EN.Certificate.SharedKeys.v02892, maskMove18), (EN.Certificate.SharedKeys.v03003, maskMove56), (EN.Certificate.SharedKeys.v03449, maskMove14)]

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
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-410227) 67108864, #[(⟨4, 15, 0, 3, #[0, 1, 0, 0]⟩, 1), (⟨4, 15, 0, 3, #[0, 2, 0, 0]⟩, -1), (⟨5, 59, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00379, maskMove1), (EN.Certificate.SharedKeys.v01135, maskMove57), (EN.Certificate.SharedKeys.v01509, maskMove20), (EN.Certificate.SharedKeys.v02096, maskMove9), (EN.Certificate.SharedKeys.v02334, maskMove10), (EN.Certificate.SharedKeys.v02601, maskMove58), (EN.Certificate.SharedKeys.v02892, maskMove18), (EN.Certificate.SharedKeys.v03203, maskMove13), (EN.Certificate.SharedKeys.v03449, maskMove14)]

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
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (586423) 67108864, #[(⟨4, 15, 0, 3, #[0, 1, 0, 0]⟩, 1), (⟨4, 15, 0, 3, #[0, 1, 1, 0]⟩, -1), (⟨5, 59, 1, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 1, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00376, maskMove1), (EN.Certificate.SharedKeys.v01208, maskMove7), (EN.Certificate.SharedKeys.v01584, maskMove8), (EN.Certificate.SharedKeys.v02096, maskMove9), (EN.Certificate.SharedKeys.v02334, maskMove10), (EN.Certificate.SharedKeys.v02739, maskMove11), (EN.Certificate.SharedKeys.v03003, maskMove56), (EN.Certificate.SharedKeys.v03203, maskMove13), (EN.Certificate.SharedKeys.v03449, maskMove14)]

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
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-101525) 67108864, #[(⟨4, 15, 0, 3, #[0, 1, 0, 0]⟩, 1), (⟨4, 15, 0, 3, #[0, 1, 0, 1]⟩, -1), (⟨5, 185, 4, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 207, 0, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 6, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00374, maskMove1), (EN.Certificate.SharedKeys.v01997, maskMove15), (EN.Certificate.SharedKeys.v02468, maskMove55), (EN.Certificate.SharedKeys.v02601, maskMove58), (EN.Certificate.SharedKeys.v02892, maskMove18), (EN.Certificate.SharedKeys.v02739, maskMove11), (EN.Certificate.SharedKeys.v03003, maskMove56), (EN.Certificate.SharedKeys.v03203, maskMove13), (EN.Certificate.SharedKeys.v03449, maskMove14)]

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
  replayPatternAt 3 ⟨59, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-294157) 33554432, #[(⟨5, 59, 0, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 59, 0, 1, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 123, 0, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 0, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 759, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 761, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 0, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1915, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 5, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01131, maskMove59), (EN.Certificate.SharedKeys.v03988, maskMove60), (EN.Certificate.SharedKeys.v04260, maskMove61), (EN.Certificate.SharedKeys.v05243, maskMove62), (EN.Certificate.SharedKeys.v05889, maskMove63), (EN.Certificate.SharedKeys.v06076, maskMove64), (EN.Certificate.SharedKeys.v06418, maskMove65), (EN.Certificate.SharedKeys.v08664, maskMove66), (EN.Certificate.SharedKeys.v08922, maskMove67), (EN.Certificate.SharedKeys.v05529, maskMove68), (EN.Certificate.SharedKeys.v06448, maskMove69), (EN.Certificate.SharedKeys.v08366, maskMove70), (EN.Certificate.SharedKeys.v08944, maskMove71), (EN.Certificate.SharedKeys.v09648, maskMove72), (EN.Certificate.SharedKeys.v10235, maskMove73), (EN.Certificate.SharedKeys.v10644, maskMove74), (EN.Certificate.SharedKeys.v10878, maskMove75)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04960
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04976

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
  source := 16491
  destination := 694
  witness := ⟨#[2, 0, 3, 5, 1, 4], #[1, 4, 0, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 16507
  destination := 761
  witness := ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 4
  source := 16747
  destination := 701
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 4
  source := 16763
  destination := 763
  witness := ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 4
  source := 18539
  destination := 1749
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 18555
  destination := 1781
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 4
  source := 18795
  destination := 1751
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 4
  source := 18811
  destination := 1783
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 4
  source := 24683
  destination := 1881
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 24699
  destination := 1883
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 24939
  destination := 1883
  witness := ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 24955
  destination := 1915
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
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
  level := 4
  source := 123
  destination := 123
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 379
  destination := 247
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 2171
  destination := 695
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 2427
  destination := 759
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 8315
  destination := 701
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 8571
  destination := 763
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 10363
  destination := 1751
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 10619
  destination := 1783
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 2155
  destination := 691
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 2411
  destination := 695
  witness := ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 10347
  destination := 1749
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 10603
  destination := 1781
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 8299
  destination := 694
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 8555
  destination := 761
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 4
  source := 694
  destination := 694
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 2422
  destination := 2422
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 3446
  destination := 2926
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 18806
  destination := 2937
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 19830
  destination := 6894
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 133494
  destination := 6830
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 134518
  destination := 7086
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 149878
  destination := 39534
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 150902
  destination := 39662
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 526710
  destination := 6841
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 527734
  destination := 39541
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 543094
  destination := 7093
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 544118
  destination := 39667
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 657782
  destination := 43821
  witness := ⟨#[0, 5, 1, 4, 2, 6, 3], #[0, 2, 4, 6, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 658806
  destination := 43885
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 674166
  destination := 43891
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 675190
  destination := 44013
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1050998
  destination := 41954
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1052022
  destination := 41958
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1067382
  destination := 42221
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1068406
  destination := 44006
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1182070
  destination := 44008
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1183094
  destination := 44010
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1198454
  destination := 44461
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1199478
  destination := 44463
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1575286
  destination := 44339
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1576310
  destination := 44467
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1591670
  destination := 44403
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1592694
  destination := 44471
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1706358
  destination := 44473
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1707382
  destination := 44475
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1722742
  destination := 44477
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1723766
  destination := 44479
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 3414
  destination := 2546
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 19798
  destination := 6890
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 134486
  destination := 6892
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 150870
  destination := 39658
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 527702
  destination := 39537
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 544086
  destination := 39665
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 658774
  destination := 43884
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 675158
  destination := 44012
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1051990
  destination := 39540
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1068374
  destination := 43878
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1183062
  destination := 43892
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1199446
  destination := 44462
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1576278
  destination := 44466
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1592662
  destination := 44470
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1707350
  destination := 44474
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1723734
  destination := 44478
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 18774
  destination := 2859
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 149846
  destination := 39526
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 543062
  destination := 7089
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 674134
  destination := 43889
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 1067350
  destination := 42101
  witness := ⟨#[1, 3, 0, 6, 4, 2, 5], #[2, 0, 5, 1, 4, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1198422
  destination := 44460
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 1591638
  destination := 44341
  witness := ⟨#[1, 5, 0, 6, 2, 4, 3], #[2, 0, 4, 6, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1722710
  destination := 44476
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 133462
  destination := 6821
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 657750
  destination := 43814
  witness := ⟨#[0, 5, 2, 3, 1, 6, 4], #[0, 4, 2, 3, 6, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 1182038
  destination := 43888
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 1706326
  destination := 44472
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 526678
  destination := 6826
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 1575254
  destination := 44337
  witness := ⟨#[1, 5, 0, 6, 2, 4, 3], #[2, 0, 4, 6, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 1050966
  destination := 39524
  witness := ⟨#[3, 1, 2, 4, 5, 0, 6], #[5, 1, 2, 0, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 1
  source := 7
  destination := 7
  witness := ⟨#[0, 1, 2], #[0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 2
  source := 27
  destination := 15
  witness := ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 2
  source := 59
  destination := 31
  witness := ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 2
  source := 43
  destination := 15
  witness := ⟨#[1, 2, 0, 3], #[2, 0, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 2
  source := 47
  destination := 31
  witness := ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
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
  source := 287
  destination := 63
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 3
  source := 343
  destination := 187
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 3
  source := 351
  destination := 191
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 3
  source := 791
  destination := 221
  witness := ⟨#[1, 4, 0, 2, 3], #[2, 0, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 3
  source := 799
  destination := 223
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 3
  source := 855
  destination := 254
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 3
  source := 863
  destination := 255
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 3
  source := 535
  destination := 185
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 3
  source := 543
  destination := 207
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 3
  source := 599
  destination := 221
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 3
  source := 607
  destination := 223
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove115 : CheckedMaskMove where
  level := 3
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove116 : CheckedMaskMove where
  level := 3
  source := 95
  destination := 63
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-574765) 67108864, #[(⟨5, 59, 0, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 59, 0, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 694, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1749, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1883, 0, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1915, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 5, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01122, maskMove0), (EN.Certificate.SharedKeys.v05106, maskMove1), (EN.Certificate.SharedKeys.v06097, maskMove2), (EN.Certificate.SharedKeys.v05529, maskMove3), (EN.Certificate.SharedKeys.v06448, maskMove4), (EN.Certificate.SharedKeys.v08248, maskMove5), (EN.Certificate.SharedKeys.v08686, maskMove6), (EN.Certificate.SharedKeys.v08366, maskMove7), (EN.Certificate.SharedKeys.v08944, maskMove8), (EN.Certificate.SharedKeys.v09522, maskMove9), (EN.Certificate.SharedKeys.v09633, maskMove10), (EN.Certificate.SharedKeys.v09648, maskMove11), (EN.Certificate.SharedKeys.v10235, maskMove12), (EN.Certificate.SharedKeys.v10360, maskMove13), (EN.Certificate.SharedKeys.v10629, maskMove14), (EN.Certificate.SharedKeys.v10644, maskMove15), (EN.Certificate.SharedKeys.v10878, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-286727) 67108864, #[(⟨5, 59, 0, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 59, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 123, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 247, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 761, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 759, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1915, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01136, maskMove0), (EN.Certificate.SharedKeys.v03974, maskMove17), (EN.Certificate.SharedKeys.v04260, maskMove18), (EN.Certificate.SharedKeys.v05221, maskMove19), (EN.Certificate.SharedKeys.v05889, maskMove20), (EN.Certificate.SharedKeys.v05505, maskMove21), (EN.Certificate.SharedKeys.v06418, maskMove22), (EN.Certificate.SharedKeys.v08351, maskMove23), (EN.Certificate.SharedKeys.v08922, maskMove24), (EN.Certificate.SharedKeys.v06097, maskMove2), (EN.Certificate.SharedKeys.v06448, maskMove4), (EN.Certificate.SharedKeys.v08686, maskMove6), (EN.Certificate.SharedKeys.v08944, maskMove8), (EN.Certificate.SharedKeys.v09633, maskMove10), (EN.Certificate.SharedKeys.v10235, maskMove12), (EN.Certificate.SharedKeys.v10629, maskMove14), (EN.Certificate.SharedKeys.v10878, maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (714495) 67108864, #[(⟨5, 59, 0, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 59, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 691, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 695, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 759, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 5, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01127, maskMove0), (EN.Certificate.SharedKeys.v04910, maskMove25), (EN.Certificate.SharedKeys.v05221, maskMove19), (EN.Certificate.SharedKeys.v05243, maskMove26), (EN.Certificate.SharedKeys.v05889, maskMove20), (EN.Certificate.SharedKeys.v08235, maskMove27), (EN.Certificate.SharedKeys.v08351, maskMove23), (EN.Certificate.SharedKeys.v08664, maskMove28), (EN.Certificate.SharedKeys.v08922, maskMove24), (EN.Certificate.SharedKeys.v08248, maskMove5), (EN.Certificate.SharedKeys.v08686, maskMove6), (EN.Certificate.SharedKeys.v08366, maskMove7), (EN.Certificate.SharedKeys.v08944, maskMove8), (EN.Certificate.SharedKeys.v10360, maskMove13), (EN.Certificate.SharedKeys.v10629, maskMove14), (EN.Certificate.SharedKeys.v10644, maskMove15), (EN.Certificate.SharedKeys.v10878, maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 1), (0, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-1842127) 67108864, #[(⟨5, 59, 0, 1, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 59, 0, 1, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 694, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 761, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1883, 0, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1915, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 5, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01124, maskMove0), (EN.Certificate.SharedKeys.v05074, maskMove29), (EN.Certificate.SharedKeys.v05505, maskMove21), (EN.Certificate.SharedKeys.v06076, maskMove30), (EN.Certificate.SharedKeys.v06418, maskMove22), (EN.Certificate.SharedKeys.v08235, maskMove27), (EN.Certificate.SharedKeys.v08351, maskMove23), (EN.Certificate.SharedKeys.v08664, maskMove28), (EN.Certificate.SharedKeys.v08922, maskMove24), (EN.Certificate.SharedKeys.v09522, maskMove9), (EN.Certificate.SharedKeys.v09633, maskMove10), (EN.Certificate.SharedKeys.v09648, maskMove11), (EN.Certificate.SharedKeys.v10235, maskMove12), (EN.Certificate.SharedKeys.v10360, maskMove13), (EN.Certificate.SharedKeys.v10629, maskMove14), (EN.Certificate.SharedKeys.v10644, maskMove15), (EN.Certificate.SharedKeys.v10878, maskMove16)]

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
  replayPatternAt 4 ⟨694, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-3735181) 67108864, #[(⟨6, 694, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2422, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2937, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05107, maskMove31), (EN.Certificate.SharedKeys.v16287, maskMove32), (EN.Certificate.SharedKeys.v16940, maskMove33), (EN.Certificate.SharedKeys.v17036, maskMove34), (EN.Certificate.SharedKeys.v18520, maskMove35), (EN.Certificate.SharedKeys.v18132, maskMove36), (EN.Certificate.SharedKeys.v18871, maskMove37), (EN.Certificate.SharedKeys.v21963, maskMove38), (EN.Certificate.SharedKeys.v22586, maskMove39), (EN.Certificate.SharedKeys.v18221, maskMove40), (EN.Certificate.SharedKeys.v22186, maskMove41), (EN.Certificate.SharedKeys.v19059, maskMove42), (EN.Certificate.SharedKeys.v22760, maskMove43), (EN.Certificate.SharedKeys.v25672, maskMove44), (EN.Certificate.SharedKeys.v25883, maskMove45), (EN.Certificate.SharedKeys.v26033, maskMove46), (EN.Certificate.SharedKeys.v26793, maskMove47), (EN.Certificate.SharedKeys.v24162, maskMove48), (EN.Certificate.SharedKeys.v24229, maskMove49), (EN.Certificate.SharedKeys.v24717, maskMove50), (EN.Certificate.SharedKeys.v26448, maskMove51), (EN.Certificate.SharedKeys.v26531, maskMove52), (EN.Certificate.SharedKeys.v26641, maskMove53), (EN.Certificate.SharedKeys.v28116, maskMove54), (EN.Certificate.SharedKeys.v28240, maskMove55), (EN.Certificate.SharedKeys.v27424, maskMove56), (EN.Certificate.SharedKeys.v28294, maskMove57), (EN.Certificate.SharedKeys.v27732, maskMove58), (EN.Certificate.SharedKeys.v28417, maskMove59), (EN.Certificate.SharedKeys.v28517, maskMove60), (EN.Certificate.SharedKeys.v28638, maskMove61), (EN.Certificate.SharedKeys.v28759, maskMove62), (EN.Certificate.SharedKeys.v28903, maskMove63)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (18941) 2097152, #[(⟨6, 694, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2546, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6890, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05106, maskMove31), (EN.Certificate.SharedKeys.v16430, maskMove64), (EN.Certificate.SharedKeys.v16940, maskMove33), (EN.Certificate.SharedKeys.v18393, maskMove65), (EN.Certificate.SharedKeys.v18520, maskMove35), (EN.Certificate.SharedKeys.v18459, maskMove66), (EN.Certificate.SharedKeys.v18871, maskMove37), (EN.Certificate.SharedKeys.v22529, maskMove67), (EN.Certificate.SharedKeys.v22586, maskMove39), (EN.Certificate.SharedKeys.v22054, maskMove68), (EN.Certificate.SharedKeys.v22186, maskMove41), (EN.Certificate.SharedKeys.v22682, maskMove69), (EN.Certificate.SharedKeys.v22760, maskMove43), (EN.Certificate.SharedKeys.v25846, maskMove70), (EN.Certificate.SharedKeys.v25883, maskMove45), (EN.Certificate.SharedKeys.v26727, maskMove71), (EN.Certificate.SharedKeys.v26793, maskMove47), (EN.Certificate.SharedKeys.v22177, maskMove72), (EN.Certificate.SharedKeys.v24229, maskMove49), (EN.Certificate.SharedKeys.v25766, maskMove73), (EN.Certificate.SharedKeys.v26448, maskMove51), (EN.Certificate.SharedKeys.v26098, maskMove74), (EN.Certificate.SharedKeys.v26641, maskMove53), (EN.Certificate.SharedKeys.v28174, maskMove75), (EN.Certificate.SharedKeys.v28240, maskMove55), (EN.Certificate.SharedKeys.v28263, maskMove76), (EN.Certificate.SharedKeys.v28294, maskMove57), (EN.Certificate.SharedKeys.v28351, maskMove77), (EN.Certificate.SharedKeys.v28417, maskMove59), (EN.Certificate.SharedKeys.v28572, maskMove78), (EN.Certificate.SharedKeys.v28638, maskMove61), (EN.Certificate.SharedKeys.v28825, maskMove79), (EN.Certificate.SharedKeys.v28903, maskMove63)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex1 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (59663) 33554432, #[(⟨6, 694, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2859, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2937, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6890, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05105, maskMove31), (EN.Certificate.SharedKeys.v16696, maskMove80), (EN.Certificate.SharedKeys.v17036, maskMove34), (EN.Certificate.SharedKeys.v18393, maskMove65), (EN.Certificate.SharedKeys.v18520, maskMove35), (EN.Certificate.SharedKeys.v21827, maskMove81), (EN.Certificate.SharedKeys.v21963, maskMove38), (EN.Certificate.SharedKeys.v22529, maskMove67), (EN.Certificate.SharedKeys.v22586, maskMove39), (EN.Certificate.SharedKeys.v18942, maskMove82), (EN.Certificate.SharedKeys.v19059, maskMove42), (EN.Certificate.SharedKeys.v22682, maskMove69), (EN.Certificate.SharedKeys.v22760, maskMove43), (EN.Certificate.SharedKeys.v25987, maskMove83), (EN.Certificate.SharedKeys.v26033, maskMove46), (EN.Certificate.SharedKeys.v26727, maskMove71), (EN.Certificate.SharedKeys.v26793, maskMove47), (EN.Certificate.SharedKeys.v24483, maskMove84), (EN.Certificate.SharedKeys.v24717, maskMove50), (EN.Certificate.SharedKeys.v25766, maskMove73), (EN.Certificate.SharedKeys.v26448, maskMove51), (EN.Certificate.SharedKeys.v28082, maskMove85), (EN.Certificate.SharedKeys.v28116, maskMove54), (EN.Certificate.SharedKeys.v28174, maskMove75), (EN.Certificate.SharedKeys.v28240, maskMove55), (EN.Certificate.SharedKeys.v27468, maskMove86), (EN.Certificate.SharedKeys.v27732, maskMove58), (EN.Certificate.SharedKeys.v28351, maskMove77), (EN.Certificate.SharedKeys.v28417, maskMove59), (EN.Certificate.SharedKeys.v28693, maskMove87), (EN.Certificate.SharedKeys.v28759, maskMove62), (EN.Certificate.SharedKeys.v28825, maskMove79), (EN.Certificate.SharedKeys.v28903, maskMove63)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex2 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (285697) 33554432, #[(⟨6, 694, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6821, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05104, maskMove31), (EN.Certificate.SharedKeys.v17931, maskMove88), (EN.Certificate.SharedKeys.v18132, maskMove36), (EN.Certificate.SharedKeys.v18459, maskMove66), (EN.Certificate.SharedKeys.v18871, maskMove37), (EN.Certificate.SharedKeys.v21827, maskMove81), (EN.Certificate.SharedKeys.v21963, maskMove38), (EN.Certificate.SharedKeys.v22529, maskMove67), (EN.Certificate.SharedKeys.v22586, maskMove39), (EN.Certificate.SharedKeys.v25625, maskMove89), (EN.Certificate.SharedKeys.v25672, maskMove44), (EN.Certificate.SharedKeys.v25846, maskMove70), (EN.Certificate.SharedKeys.v25883, maskMove45), (EN.Certificate.SharedKeys.v25987, maskMove83), (EN.Certificate.SharedKeys.v26033, maskMove46), (EN.Certificate.SharedKeys.v26727, maskMove71), (EN.Certificate.SharedKeys.v26793, maskMove47), (EN.Certificate.SharedKeys.v25979, maskMove90), (EN.Certificate.SharedKeys.v26531, maskMove52), (EN.Certificate.SharedKeys.v26098, maskMove74), (EN.Certificate.SharedKeys.v26641, maskMove53), (EN.Certificate.SharedKeys.v28082, maskMove85), (EN.Certificate.SharedKeys.v28116, maskMove54), (EN.Certificate.SharedKeys.v28174, maskMove75), (EN.Certificate.SharedKeys.v28240, maskMove55), (EN.Certificate.SharedKeys.v28462, maskMove91), (EN.Certificate.SharedKeys.v28517, maskMove60), (EN.Certificate.SharedKeys.v28572, maskMove78), (EN.Certificate.SharedKeys.v28638, maskMove61), (EN.Certificate.SharedKeys.v28693, maskMove87), (EN.Certificate.SharedKeys.v28759, maskMove62), (EN.Certificate.SharedKeys.v28825, maskMove79), (EN.Certificate.SharedKeys.v28903, maskMove63)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex3 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-649747) 16777216, #[(⟨6, 694, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6826, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05103, maskMove31), (EN.Certificate.SharedKeys.v17997, maskMove92), (EN.Certificate.SharedKeys.v18221, maskMove40), (EN.Certificate.SharedKeys.v22054, maskMove68), (EN.Certificate.SharedKeys.v22186, maskMove41), (EN.Certificate.SharedKeys.v18942, maskMove82), (EN.Certificate.SharedKeys.v19059, maskMove42), (EN.Certificate.SharedKeys.v22682, maskMove69), (EN.Certificate.SharedKeys.v22760, maskMove43), (EN.Certificate.SharedKeys.v25625, maskMove89), (EN.Certificate.SharedKeys.v25672, maskMove44), (EN.Certificate.SharedKeys.v25846, maskMove70), (EN.Certificate.SharedKeys.v25883, maskMove45), (EN.Certificate.SharedKeys.v25987, maskMove83), (EN.Certificate.SharedKeys.v26033, maskMove46), (EN.Certificate.SharedKeys.v26727, maskMove71), (EN.Certificate.SharedKeys.v26793, maskMove47), (EN.Certificate.SharedKeys.v27400, maskMove93), (EN.Certificate.SharedKeys.v27424, maskMove56), (EN.Certificate.SharedKeys.v28263, maskMove76), (EN.Certificate.SharedKeys.v28294, maskMove57), (EN.Certificate.SharedKeys.v27468, maskMove86), (EN.Certificate.SharedKeys.v27732, maskMove58), (EN.Certificate.SharedKeys.v28351, maskMove77), (EN.Certificate.SharedKeys.v28417, maskMove59), (EN.Certificate.SharedKeys.v28462, maskMove91), (EN.Certificate.SharedKeys.v28517, maskMove60), (EN.Certificate.SharedKeys.v28572, maskMove78), (EN.Certificate.SharedKeys.v28638, maskMove61), (EN.Certificate.SharedKeys.v28693, maskMove87), (EN.Certificate.SharedKeys.v28759, maskMove62), (EN.Certificate.SharedKeys.v28825, maskMove79), (EN.Certificate.SharedKeys.v28903, maskMove63)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex4 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (2204285) 67108864, #[(⟨6, 694, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39524, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05102, maskMove31), (EN.Certificate.SharedKeys.v21798, maskMove94), (EN.Certificate.SharedKeys.v24162, maskMove48), (EN.Certificate.SharedKeys.v22177, maskMove72), (EN.Certificate.SharedKeys.v24229, maskMove49), (EN.Certificate.SharedKeys.v24483, maskMove84), (EN.Certificate.SharedKeys.v24717, maskMove50), (EN.Certificate.SharedKeys.v25766, maskMove73), (EN.Certificate.SharedKeys.v26448, maskMove51), (EN.Certificate.SharedKeys.v25979, maskMove90), (EN.Certificate.SharedKeys.v26531, maskMove52), (EN.Certificate.SharedKeys.v26098, maskMove74), (EN.Certificate.SharedKeys.v26641, maskMove53), (EN.Certificate.SharedKeys.v28082, maskMove85), (EN.Certificate.SharedKeys.v28116, maskMove54), (EN.Certificate.SharedKeys.v28174, maskMove75), (EN.Certificate.SharedKeys.v28240, maskMove55), (EN.Certificate.SharedKeys.v27400, maskMove93), (EN.Certificate.SharedKeys.v27424, maskMove56), (EN.Certificate.SharedKeys.v28263, maskMove76), (EN.Certificate.SharedKeys.v28294, maskMove57), (EN.Certificate.SharedKeys.v27468, maskMove86), (EN.Certificate.SharedKeys.v27732, maskMove58), (EN.Certificate.SharedKeys.v28351, maskMove77), (EN.Certificate.SharedKeys.v28417, maskMove59), (EN.Certificate.SharedKeys.v28462, maskMove91), (EN.Certificate.SharedKeys.v28517, maskMove60), (EN.Certificate.SharedKeys.v28572, maskMove78), (EN.Certificate.SharedKeys.v28638, maskMove61), (EN.Certificate.SharedKeys.v28693, maskMove87), (EN.Certificate.SharedKeys.v28759, maskMove62), (EN.Certificate.SharedKeys.v28825, maskMove79), (EN.Certificate.SharedKeys.v28903, maskMove63)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex5 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 1), #[0, 1, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-447331) 16777216, #[(⟨3, 7, 0, 0, #[0, 1, 1]⟩, 1), (⟨3, 7, 0, 0, #[0, 2, 1]⟩, -1), (⟨4, 15, 0, 0, #[1, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[1, 1, 0, 0]⟩, -1), (⟨4, 31, 0, 0, #[0, 1, 0, 1]⟩, -1), (⟨4, 63, 0, 0, #[0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00079, maskMove95), (EN.Certificate.SharedKeys.v00292, maskMove96), (EN.Certificate.SharedKeys.v00531, maskMove97), (EN.Certificate.SharedKeys.v00601, maskMove98), (EN.Certificate.SharedKeys.v00684, maskMove99)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 1), #[0, 1, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-1270765) 67108864, #[(⟨3, 7, 0, 0, #[0, 1, 1]⟩, 1), (⟨3, 7, 0, 0, #[0, 1, 2]⟩, -1), (⟨4, 15, 3, 3, #[1, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[1, 1, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 1, 1, 0]⟩, -1), (⟨4, 63, 0, 0, #[0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00076, maskMove95), (EN.Certificate.SharedKeys.v00462, maskMove100), (EN.Certificate.SharedKeys.v00588, maskMove101), (EN.Certificate.SharedKeys.v00601, maskMove98), (EN.Certificate.SharedKeys.v00684, maskMove99)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 1), #[0, 1, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-2633757) 67108864, #[(⟨3, 7, 0, 0, #[0, 1, 1]⟩, 1), (⟨3, 7, 0, 0, #[1, 1, 1]⟩, -1), (⟨4, 15, 0, 0, #[0, 1, 1, 0]⟩, -1), (⟨4, 31, 0, 0, #[0, 1, 0, 1]⟩, -1), (⟨4, 31, 1, 1, #[0, 1, 1, 0]⟩, -1), (⟨4, 63, 0, 0, #[0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00085, maskMove95), (EN.Certificate.SharedKeys.v00282, maskMove102), (EN.Certificate.SharedKeys.v00531, maskMove97), (EN.Certificate.SharedKeys.v00588, maskMove101), (EN.Certificate.SharedKeys.v00684, maskMove99)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 2 ⟨15, (1, 2), (1, 2), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-2680729) 67108864, #[(⟨4, 15, 3, 3, #[0, 0, 1, 1]⟩, 1), (⟨4, 15, 3, 3, #[0, 0, 2, 1]⟩, -1), (⟨5, 59, 1, 1, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 3, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 4, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 223, 6, 6, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 187, 4, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 254, 7, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 191, 4, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 255, 7, 7, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00454, maskMove102), (EN.Certificate.SharedKeys.v01179, maskMove103), (EN.Certificate.SharedKeys.v01668, maskMove104), (EN.Certificate.SharedKeys.v02209, maskMove105), (EN.Certificate.SharedKeys.v02395, maskMove106), (EN.Certificate.SharedKeys.v02735, maskMove107), (EN.Certificate.SharedKeys.v03067, maskMove108), (EN.Certificate.SharedKeys.v03266, maskMove109), (EN.Certificate.SharedKeys.v03512, maskMove110)]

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
  replayPatternAt 2 ⟨15, (1, 2), (1, 2), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-1742777) 33554432, #[(⟨4, 15, 3, 3, #[0, 0, 1, 1]⟩, 1), (⟨4, 15, 3, 3, #[0, 0, 1, 2]⟩, -1), (⟨5, 185, 7, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 3, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 207, 6, 6, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 6, 6, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 254, 7, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 255, 7, 7, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00452, maskMove102), (EN.Certificate.SharedKeys.v02025, maskMove111), (EN.Certificate.SharedKeys.v02497, maskMove112), (EN.Certificate.SharedKeys.v02724, maskMove113), (EN.Certificate.SharedKeys.v03059, maskMove114), (EN.Certificate.SharedKeys.v02735, maskMove107), (EN.Certificate.SharedKeys.v03067, maskMove108), (EN.Certificate.SharedKeys.v03266, maskMove109), (EN.Certificate.SharedKeys.v03512, maskMove110)]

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
  replayPatternAt 2 ⟨15, (1, 2), (1, 2), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-136277) 16777216, #[(⟨4, 15, 3, 3, #[0, 0, 1, 1]⟩, 1), (⟨4, 15, 3, 3, #[1, 0, 1, 1]⟩, -1), (⟨5, 31, 4, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 63, 4, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 207, 6, 6, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 6, 6, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 63, 4, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 191, 4, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 255, 7, 7, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00463, maskMove102), (EN.Certificate.SharedKeys.v00990, maskMove115), (EN.Certificate.SharedKeys.v01664, maskMove116), (EN.Certificate.SharedKeys.v01668, maskMove104), (EN.Certificate.SharedKeys.v02395, maskMove106), (EN.Certificate.SharedKeys.v02497, maskMove112), (EN.Certificate.SharedKeys.v03059, maskMove114), (EN.Certificate.SharedKeys.v03067, maskMove108), (EN.Certificate.SharedKeys.v03512, maskMove110)]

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

end EN.Certificate.ReplayDegreeRows.Rows04976
end
