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
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCompact.Counts3Part000
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694
public import ENReplay.Keys.P001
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

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows04864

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
  source := 31
  destination := 31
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
  source := 287
  destination := 63
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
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
  source := 543
  destination := 207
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
  source := 799
  destination := 223
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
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
  source := 279
  destination := 59
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 3
  source := 343
  destination := 187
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
  source := 855
  destination := 254
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 3
  source := 185
  destination := 185
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 2665
  destination := 694
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 4
  source := 2681
  destination := 762
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 2921
  destination := 923
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 4
  source := 2937
  destination := 1781
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 10857
  destination := 1780
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 10873
  destination := 1788
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 11113
  destination := 5873
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 11129
  destination := 5875
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 19049
  destination := 1881
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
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
  source := 19305
  destination := 1885
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 19321
  destination := 5943
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 27241
  destination := 5948
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 27257
  destination := 5949
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 27497
  destination := 5950
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 27513
  destination := 5951
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 633
  destination := 633
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 4
  source := 889
  destination := 761
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 4
  source := 8825
  destination := 762
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 4
  source := 9081
  destination := 1781
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 4
  source := 17017
  destination := 5907
  witness := ⟨#[2, 0, 1, 5, 3, 4], #[1, 2, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 4
  source := 17273
  destination := 5911
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 4
  source := 25209
  destination := 5941
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 4
  source := 25465
  destination := 5943
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 4
  source := 873
  destination := 663
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 4
  source := 9065
  destination := 923
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 4
  source := 17257
  destination := 926
  witness := ⟨#[4, 0, 2, 3, 1, 5], #[1, 4, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 4
  source := 25449
  destination := 1885
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 4
  source := 8809
  destination := 694
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 4
  source := 25193
  destination := 1881
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 4
  source := 17001
  destination := 760
  witness := ⟨#[4, 1, 2, 3, 0, 5], #[4, 1, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 3
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 3
  source := 543
  destination := 207
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 3
  source := 87
  destination := 59
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 3
  source := 599
  destination := 221
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 3
  source := 535
  destination := 185
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 3
  source := 59
  destination := 59
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 4
  source := 363
  destination := 123
  witness := ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 4
  source := 379
  destination := 247
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 4
  source := 2411
  destination := 695
  witness := ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 4
  source := 2427
  destination := 759
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 8555
  destination := 761
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 4
  source := 8571
  destination := 763
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 4
  source := 10603
  destination := 1781
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 10619
  destination := 1783
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 16747
  destination := 701
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 16763
  destination := 763
  witness := ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 18795
  destination := 1751
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 18811
  destination := 1783
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 24939
  destination := 1883
  witness := ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 24955
  destination := 1915
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 26987
  destination := 1917
  witness := ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 27003
  destination := 1919
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 16491
  destination := 694
  witness := ⟨#[2, 0, 3, 5, 1, 4], #[1, 4, 0, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 16507
  destination := 761
  witness := ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 18539
  destination := 1749
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 18555
  destination := 1781
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 24683
  destination := 1881
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 24699
  destination := 1883
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 26731
  destination := 1916
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 26747
  destination := 1917
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 3
  source := 59
  destination := 59
  witness := ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 123
  destination := 123
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 2171
  destination := 695
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 8315
  destination := 701
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 10363
  destination := 1751
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 2155
  destination := 691
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 10347
  destination := 1749
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 8299
  destination := 694
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 1), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-563115) 33554432, #[(⟨4, 15, 0, 0, #[0, 1, 0, 1]⟩, 1), (⟨4, 15, 0, 0, #[1, 1, 0, 1]⟩, -1), (⟨5, 31, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 63, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 207, 0, 0, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 191, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00296, maskMove0), (EN.Certificate.SharedKeys.v00884, maskMove1), (EN.Certificate.SharedKeys.v01454, maskMove2), (EN.Certificate.SharedKeys.v01527, maskMove3), (EN.Certificate.SharedKeys.v02284, maskMove4), (EN.Certificate.SharedKeys.v02429, maskMove5), (EN.Certificate.SharedKeys.v02797, maskMove6), (EN.Certificate.SharedKeys.v02928, maskMove7), (EN.Certificate.SharedKeys.v03342, maskMove8)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 1), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-551193) 16777216, #[(⟨4, 15, 0, 0, #[0, 1, 0, 1]⟩, 1), (⟨4, 15, 0, 0, #[0, 1, 1, 1]⟩, -1), (⟨5, 59, 1, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 187, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 191, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00283, maskMove0), (EN.Certificate.SharedKeys.v01169, maskMove9), (EN.Certificate.SharedKeys.v01527, maskMove3), (EN.Certificate.SharedKeys.v02039, maskMove10), (EN.Certificate.SharedKeys.v02284, maskMove4), (EN.Certificate.SharedKeys.v02721, maskMove11), (EN.Certificate.SharedKeys.v02928, maskMove7), (EN.Certificate.SharedKeys.v03096, maskMove12), (EN.Certificate.SharedKeys.v03342, maskMove8)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨185, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-125897) 4194304, #[(⟨5, 185, 4, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 185, 4, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 694, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1780, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5875, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01963, maskMove13), (EN.Certificate.SharedKeys.v05072, maskMove14), (EN.Certificate.SharedKeys.v06338, maskMove15), (EN.Certificate.SharedKeys.v07101, maskMove16), (EN.Certificate.SharedKeys.v08807, maskMove17), (EN.Certificate.SharedKeys.v08621, maskMove18), (EN.Certificate.SharedKeys.v09159, maskMove19), (EN.Certificate.SharedKeys.v11985, maskMove20), (EN.Certificate.SharedKeys.v12104, maskMove21), (EN.Certificate.SharedKeys.v09512, maskMove22), (EN.Certificate.SharedKeys.v12520, maskMove23), (EN.Certificate.SharedKeys.v09804, maskMove24), (EN.Certificate.SharedKeys.v12591, maskMove25), (EN.Certificate.SharedKeys.v12749, maskMove26), (EN.Certificate.SharedKeys.v13007, maskMove27), (EN.Certificate.SharedKeys.v13058, maskMove28), (EN.Certificate.SharedKeys.v13366, maskMove29)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨185, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-124545) 8388608, #[(⟨5, 185, 4, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 185, 4, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 633, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1788, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5907, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01972, maskMove13), (EN.Certificate.SharedKeys.v04541, maskMove30), (EN.Certificate.SharedKeys.v06166, maskMove31), (EN.Certificate.SharedKeys.v06338, maskMove15), (EN.Certificate.SharedKeys.v08807, maskMove17), (EN.Certificate.SharedKeys.v06399, maskMove32), (EN.Certificate.SharedKeys.v08868, maskMove33), (EN.Certificate.SharedKeys.v09159, maskMove19), (EN.Certificate.SharedKeys.v12104, maskMove21), (EN.Certificate.SharedKeys.v12290, maskMove34), (EN.Certificate.SharedKeys.v12339, maskMove35), (EN.Certificate.SharedKeys.v12520, maskMove23), (EN.Certificate.SharedKeys.v12591, maskMove25), (EN.Certificate.SharedKeys.v12567, maskMove36), (EN.Certificate.SharedKeys.v12711, maskMove37), (EN.Certificate.SharedKeys.v13007, maskMove27), (EN.Certificate.SharedKeys.v13366, maskMove29)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨185, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-1768383) 67108864, #[(⟨5, 185, 4, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 185, 4, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 663, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5873, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 926, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01967, maskMove13), (EN.Certificate.SharedKeys.v04786, maskMove38), (EN.Certificate.SharedKeys.v06166, maskMove31), (EN.Certificate.SharedKeys.v07101, maskMove16), (EN.Certificate.SharedKeys.v08807, maskMove17), (EN.Certificate.SharedKeys.v07157, maskMove39), (EN.Certificate.SharedKeys.v08868, maskMove33), (EN.Certificate.SharedKeys.v11985, maskMove20), (EN.Certificate.SharedKeys.v12104, maskMove21), (EN.Certificate.SharedKeys.v07218, maskMove40), (EN.Certificate.SharedKeys.v12339, maskMove35), (EN.Certificate.SharedKeys.v09804, maskMove24), (EN.Certificate.SharedKeys.v12591, maskMove25), (EN.Certificate.SharedKeys.v09947, maskMove41), (EN.Certificate.SharedKeys.v12711, maskMove37), (EN.Certificate.SharedKeys.v13058, maskMove28), (EN.Certificate.SharedKeys.v13366, maskMove29)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨185, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-801663) 33554432, #[(⟨5, 185, 4, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 185, 4, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 694, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1780, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1788, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5873, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5941, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01962, maskMove13), (EN.Certificate.SharedKeys.v05209, maskMove42), (EN.Certificate.SharedKeys.v06399, maskMove32), (EN.Certificate.SharedKeys.v07157, maskMove39), (EN.Certificate.SharedKeys.v08868, maskMove33), (EN.Certificate.SharedKeys.v08621, maskMove18), (EN.Certificate.SharedKeys.v09159, maskMove19), (EN.Certificate.SharedKeys.v11985, maskMove20), (EN.Certificate.SharedKeys.v12104, maskMove21), (EN.Certificate.SharedKeys.v09575, maskMove43), (EN.Certificate.SharedKeys.v12567, maskMove36), (EN.Certificate.SharedKeys.v09947, maskMove41), (EN.Certificate.SharedKeys.v12711, maskMove37), (EN.Certificate.SharedKeys.v12749, maskMove26), (EN.Certificate.SharedKeys.v13007, maskMove27), (EN.Certificate.SharedKeys.v13058, maskMove28), (EN.Certificate.SharedKeys.v13366, maskMove29)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨185, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-4278527) 67108864, #[(⟨5, 185, 4, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 185, 4, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 760, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5941, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01961, maskMove13), (EN.Certificate.SharedKeys.v06028, maskMove44), (EN.Certificate.SharedKeys.v12290, maskMove34), (EN.Certificate.SharedKeys.v07218, maskMove40), (EN.Certificate.SharedKeys.v12339, maskMove35), (EN.Certificate.SharedKeys.v09512, maskMove22), (EN.Certificate.SharedKeys.v12520, maskMove23), (EN.Certificate.SharedKeys.v09804, maskMove24), (EN.Certificate.SharedKeys.v12591, maskMove25), (EN.Certificate.SharedKeys.v09575, maskMove43), (EN.Certificate.SharedKeys.v12567, maskMove36), (EN.Certificate.SharedKeys.v09947, maskMove41), (EN.Certificate.SharedKeys.v12711, maskMove37), (EN.Certificate.SharedKeys.v12749, maskMove26), (EN.Certificate.SharedKeys.v13007, maskMove27), (EN.Certificate.SharedKeys.v13058, maskMove28), (EN.Certificate.SharedKeys.v13366, maskMove29)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-1771389) 67108864, #[(⟨4, 15, 0, 0, #[0, 1, 0, 0]⟩, 1), (⟨4, 15, 0, 0, #[1, 1, 0, 0]⟩, -1), (⟨5, 31, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00295, maskMove0), (EN.Certificate.SharedKeys.v00883, maskMove45), (EN.Certificate.SharedKeys.v01453, maskMove2), (EN.Certificate.SharedKeys.v01526, maskMove3), (EN.Certificate.SharedKeys.v02283, maskMove4), (EN.Certificate.SharedKeys.v02427, maskMove46), (EN.Certificate.SharedKeys.v02795, maskMove6), (EN.Certificate.SharedKeys.v02927, maskMove7), (EN.Certificate.SharedKeys.v03341, maskMove8)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-13933) 16777216, #[(⟨4, 15, 0, 0, #[0, 1, 0, 0]⟩, 1), (⟨4, 15, 0, 0, #[0, 2, 0, 0]⟩, -1), (⟨5, 59, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00285, maskMove0), (EN.Certificate.SharedKeys.v01114, maskMove47), (EN.Certificate.SharedKeys.v01453, maskMove2), (EN.Certificate.SharedKeys.v02038, maskMove10), (EN.Certificate.SharedKeys.v02283, maskMove4), (EN.Certificate.SharedKeys.v02559, maskMove48), (EN.Certificate.SharedKeys.v02795, maskMove6), (EN.Certificate.SharedKeys.v03095, maskMove12), (EN.Certificate.SharedKeys.v03341, maskMove8)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (1055257) 67108864, #[(⟨4, 15, 0, 0, #[0, 1, 0, 0]⟩, 1), (⟨4, 15, 0, 0, #[0, 1, 1, 0]⟩, -1), (⟨5, 59, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00282, maskMove0), (EN.Certificate.SharedKeys.v01168, maskMove9), (EN.Certificate.SharedKeys.v01526, maskMove3), (EN.Certificate.SharedKeys.v02038, maskMove10), (EN.Certificate.SharedKeys.v02283, maskMove4), (EN.Certificate.SharedKeys.v02718, maskMove11), (EN.Certificate.SharedKeys.v02927, maskMove7), (EN.Certificate.SharedKeys.v03095, maskMove12), (EN.Certificate.SharedKeys.v03341, maskMove8)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (1761653) 67108864, #[(⟨4, 15, 0, 0, #[0, 1, 0, 0]⟩, 1), (⟨4, 15, 0, 0, #[0, 1, 0, 1]⟩, -1), (⟨5, 185, 4, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 207, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00280, maskMove0), (EN.Certificate.SharedKeys.v01960, maskMove49), (EN.Certificate.SharedKeys.v02427, maskMove46), (EN.Certificate.SharedKeys.v02559, maskMove48), (EN.Certificate.SharedKeys.v02795, maskMove6), (EN.Certificate.SharedKeys.v02718, maskMove11), (EN.Certificate.SharedKeys.v02927, maskMove7), (EN.Certificate.SharedKeys.v03095, maskMove12), (EN.Certificate.SharedKeys.v03341, maskMove8)]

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
  replayPatternAt 3 ⟨59, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-468289) 67108864, #[(⟨5, 59, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 59, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 123, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 759, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 761, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1915, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01115, maskMove50), (EN.Certificate.SharedKeys.v03969, maskMove51), (EN.Certificate.SharedKeys.v04256, maskMove52), (EN.Certificate.SharedKeys.v05215, maskMove53), (EN.Certificate.SharedKeys.v05885, maskMove54), (EN.Certificate.SharedKeys.v06070, maskMove55), (EN.Certificate.SharedKeys.v06404, maskMove56), (EN.Certificate.SharedKeys.v08657, maskMove57), (EN.Certificate.SharedKeys.v08909, maskMove58), (EN.Certificate.SharedKeys.v05494, maskMove59), (EN.Certificate.SharedKeys.v06406, maskMove60), (EN.Certificate.SharedKeys.v08339, maskMove61), (EN.Certificate.SharedKeys.v08910, maskMove62), (EN.Certificate.SharedKeys.v09615, maskMove63), (EN.Certificate.SharedKeys.v10218, maskMove64), (EN.Certificate.SharedKeys.v10623, maskMove65), (EN.Certificate.SharedKeys.v10873, maskMove66)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (46603) 8388608, #[(⟨5, 59, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 59, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 694, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1749, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1883, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1915, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01109, maskMove50), (EN.Certificate.SharedKeys.v05071, maskMove67), (EN.Certificate.SharedKeys.v06072, maskMove68), (EN.Certificate.SharedKeys.v05494, maskMove59), (EN.Certificate.SharedKeys.v06406, maskMove60), (EN.Certificate.SharedKeys.v08229, maskMove69), (EN.Certificate.SharedKeys.v08658, maskMove70), (EN.Certificate.SharedKeys.v08339, maskMove61), (EN.Certificate.SharedKeys.v08910, maskMove62), (EN.Certificate.SharedKeys.v09510, maskMove71), (EN.Certificate.SharedKeys.v09614, maskMove72), (EN.Certificate.SharedKeys.v09615, maskMove63), (EN.Certificate.SharedKeys.v10218, maskMove64), (EN.Certificate.SharedKeys.v10355, maskMove73), (EN.Certificate.SharedKeys.v10622, maskMove74), (EN.Certificate.SharedKeys.v10623, maskMove65), (EN.Certificate.SharedKeys.v10873, maskMove66)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-368847) 67108864, #[(⟨5, 59, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 59, 0, 0, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 123, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 247, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 761, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 759, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1915, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01116, maskMove75), (EN.Certificate.SharedKeys.v03968, maskMove76), (EN.Certificate.SharedKeys.v04256, maskMove52), (EN.Certificate.SharedKeys.v05214, maskMove77), (EN.Certificate.SharedKeys.v05885, maskMove54), (EN.Certificate.SharedKeys.v05491, maskMove78), (EN.Certificate.SharedKeys.v06404, maskMove56), (EN.Certificate.SharedKeys.v08338, maskMove79), (EN.Certificate.SharedKeys.v08909, maskMove58), (EN.Certificate.SharedKeys.v06072, maskMove68), (EN.Certificate.SharedKeys.v06406, maskMove60), (EN.Certificate.SharedKeys.v08658, maskMove70), (EN.Certificate.SharedKeys.v08910, maskMove62), (EN.Certificate.SharedKeys.v09614, maskMove72), (EN.Certificate.SharedKeys.v10218, maskMove64), (EN.Certificate.SharedKeys.v10622, maskMove74), (EN.Certificate.SharedKeys.v10873, maskMove66)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-270545) 33554432, #[(⟨5, 59, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 59, 0, 0, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 691, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 695, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 759, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01112, maskMove50), (EN.Certificate.SharedKeys.v04905, maskMove80), (EN.Certificate.SharedKeys.v05214, maskMove77), (EN.Certificate.SharedKeys.v05215, maskMove53), (EN.Certificate.SharedKeys.v05885, maskMove54), (EN.Certificate.SharedKeys.v08228, maskMove81), (EN.Certificate.SharedKeys.v08338, maskMove79), (EN.Certificate.SharedKeys.v08657, maskMove57), (EN.Certificate.SharedKeys.v08909, maskMove58), (EN.Certificate.SharedKeys.v08229, maskMove69), (EN.Certificate.SharedKeys.v08658, maskMove70), (EN.Certificate.SharedKeys.v08339, maskMove61), (EN.Certificate.SharedKeys.v08910, maskMove62), (EN.Certificate.SharedKeys.v10355, maskMove73), (EN.Certificate.SharedKeys.v10622, maskMove74), (EN.Certificate.SharedKeys.v10623, maskMove65), (EN.Certificate.SharedKeys.v10873, maskMove66)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-894869) 67108864, #[(⟨5, 59, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 59, 0, 0, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 694, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 761, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1883, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1915, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01110, maskMove75), (EN.Certificate.SharedKeys.v05067, maskMove82), (EN.Certificate.SharedKeys.v05491, maskMove78), (EN.Certificate.SharedKeys.v06070, maskMove55), (EN.Certificate.SharedKeys.v06404, maskMove56), (EN.Certificate.SharedKeys.v08228, maskMove81), (EN.Certificate.SharedKeys.v08338, maskMove79), (EN.Certificate.SharedKeys.v08657, maskMove57), (EN.Certificate.SharedKeys.v08909, maskMove58), (EN.Certificate.SharedKeys.v09510, maskMove71), (EN.Certificate.SharedKeys.v09614, maskMove72), (EN.Certificate.SharedKeys.v09615, maskMove63), (EN.Certificate.SharedKeys.v10218, maskMove64), (EN.Certificate.SharedKeys.v10355, maskMove73), (EN.Certificate.SharedKeys.v10622, maskMove74), (EN.Certificate.SharedKeys.v10623, maskMove65), (EN.Certificate.SharedKeys.v10873, maskMove66)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04864
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04880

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
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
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
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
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
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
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
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 657750
  destination := 43814
  witness := ⟨#[0, 5, 2, 3, 1, 6, 4], #[0, 4, 2, 3, 6, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1182038
  destination := 43888
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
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
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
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
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 2
  source := 47
  destination := 31
  witness := ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 2
  source := 43
  destination := 15
  witness := ⟨#[1, 2, 0, 3], #[2, 0, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 2
  source := 59
  destination := 31
  witness := ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 2
  source := 27
  destination := 15
  witness := ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 3
  source := 87
  destination := 59
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 3
  source := 95
  destination := 63
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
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
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 3
  source := 599
  destination := 221
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 3
  source := 607
  destination := 223
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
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
  source := 791
  destination := 221
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 3
  source := 799
  destination := 223
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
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
  source := 287
  destination := 63
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 3
  source := 279
  destination := 59
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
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
  source := 2665
  destination := 694
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 2681
  destination := 762
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 2921
  destination := 923
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 2937
  destination := 1781
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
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
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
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
  source := 19049
  destination := 1881
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 19065
  destination := 5941
  witness := ⟨#[2, 1, 0, 5, 4, 3], #[2, 1, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 19305
  destination := 1885
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 4
  source := 19321
  destination := 5943
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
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
  source := 8825
  destination := 762
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 4
  source := 9081
  destination := 1781
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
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
  source := 25209
  destination := 5941
  witness := ⟨#[2, 1, 5, 0, 4, 3], #[3, 1, 0, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 4
  source := 25465
  destination := 5943
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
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
  source := 9065
  destination := 923
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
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
  source := 25449
  destination := 1885
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-3343409) 67108864, #[(⟨6, 694, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2422, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2937, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05072, maskMove0), (EN.Certificate.SharedKeys.v16282, maskMove1), (EN.Certificate.SharedKeys.v16933, maskMove2), (EN.Certificate.SharedKeys.v17032, maskMove3), (EN.Certificate.SharedKeys.v18512, maskMove4), (EN.Certificate.SharedKeys.v18127, maskMove5), (EN.Certificate.SharedKeys.v18865, maskMove6), (EN.Certificate.SharedKeys.v21958, maskMove7), (EN.Certificate.SharedKeys.v22578, maskMove8), (EN.Certificate.SharedKeys.v18216, maskMove9), (EN.Certificate.SharedKeys.v22181, maskMove10), (EN.Certificate.SharedKeys.v19053, maskMove11), (EN.Certificate.SharedKeys.v22754, maskMove12), (EN.Certificate.SharedKeys.v25668, maskMove13), (EN.Certificate.SharedKeys.v25875, maskMove14), (EN.Certificate.SharedKeys.v26027, maskMove15), (EN.Certificate.SharedKeys.v26784, maskMove16), (EN.Certificate.SharedKeys.v24159, maskMove17), (EN.Certificate.SharedKeys.v24225, maskMove18), (EN.Certificate.SharedKeys.v24711, maskMove19), (EN.Certificate.SharedKeys.v26443, maskMove20), (EN.Certificate.SharedKeys.v26527, maskMove21), (EN.Certificate.SharedKeys.v26637, maskMove22), (EN.Certificate.SharedKeys.v28108, maskMove23), (EN.Certificate.SharedKeys.v28235, maskMove24), (EN.Certificate.SharedKeys.v27419, maskMove25), (EN.Certificate.SharedKeys.v28287, maskMove26), (EN.Certificate.SharedKeys.v27726, maskMove27), (EN.Certificate.SharedKeys.v28412, maskMove28), (EN.Certificate.SharedKeys.v28512, maskMove29), (EN.Certificate.SharedKeys.v28633, maskMove30), (EN.Certificate.SharedKeys.v28754, maskMove31), (EN.Certificate.SharedKeys.v28898, maskMove32)]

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
  replayPatternAt 4 ⟨694, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-1598807) 33554432, #[(⟨6, 694, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2546, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6890, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05071, maskMove0), (EN.Certificate.SharedKeys.v16427, maskMove33), (EN.Certificate.SharedKeys.v16933, maskMove2), (EN.Certificate.SharedKeys.v18386, maskMove34), (EN.Certificate.SharedKeys.v18512, maskMove4), (EN.Certificate.SharedKeys.v18457, maskMove35), (EN.Certificate.SharedKeys.v18865, maskMove6), (EN.Certificate.SharedKeys.v22522, maskMove36), (EN.Certificate.SharedKeys.v22578, maskMove8), (EN.Certificate.SharedKeys.v22050, maskMove37), (EN.Certificate.SharedKeys.v22181, maskMove10), (EN.Certificate.SharedKeys.v22678, maskMove38), (EN.Certificate.SharedKeys.v22754, maskMove12), (EN.Certificate.SharedKeys.v25838, maskMove39), (EN.Certificate.SharedKeys.v25875, maskMove14), (EN.Certificate.SharedKeys.v26718, maskMove40), (EN.Certificate.SharedKeys.v26784, maskMove16), (EN.Certificate.SharedKeys.v22175, maskMove41), (EN.Certificate.SharedKeys.v24225, maskMove18), (EN.Certificate.SharedKeys.v25762, maskMove42), (EN.Certificate.SharedKeys.v26443, maskMove20), (EN.Certificate.SharedKeys.v26096, maskMove43), (EN.Certificate.SharedKeys.v26637, maskMove22), (EN.Certificate.SharedKeys.v28169, maskMove44), (EN.Certificate.SharedKeys.v28235, maskMove24), (EN.Certificate.SharedKeys.v28256, maskMove45), (EN.Certificate.SharedKeys.v28287, maskMove26), (EN.Certificate.SharedKeys.v28346, maskMove46), (EN.Certificate.SharedKeys.v28412, maskMove28), (EN.Certificate.SharedKeys.v28567, maskMove47), (EN.Certificate.SharedKeys.v28633, maskMove30), (EN.Certificate.SharedKeys.v28820, maskMove48), (EN.Certificate.SharedKeys.v28898, maskMove32)]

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
  replayPatternAt 4 ⟨694, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (677881) 33554432, #[(⟨6, 694, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2859, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2937, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6890, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05070, maskMove0), (EN.Certificate.SharedKeys.v16694, maskMove49), (EN.Certificate.SharedKeys.v17032, maskMove3), (EN.Certificate.SharedKeys.v18386, maskMove34), (EN.Certificate.SharedKeys.v18512, maskMove4), (EN.Certificate.SharedKeys.v21822, maskMove50), (EN.Certificate.SharedKeys.v21958, maskMove7), (EN.Certificate.SharedKeys.v22522, maskMove36), (EN.Certificate.SharedKeys.v22578, maskMove8), (EN.Certificate.SharedKeys.v18938, maskMove51), (EN.Certificate.SharedKeys.v19053, maskMove11), (EN.Certificate.SharedKeys.v22678, maskMove38), (EN.Certificate.SharedKeys.v22754, maskMove12), (EN.Certificate.SharedKeys.v25982, maskMove52), (EN.Certificate.SharedKeys.v26027, maskMove15), (EN.Certificate.SharedKeys.v26718, maskMove40), (EN.Certificate.SharedKeys.v26784, maskMove16), (EN.Certificate.SharedKeys.v24480, maskMove53), (EN.Certificate.SharedKeys.v24711, maskMove19), (EN.Certificate.SharedKeys.v25762, maskMove42), (EN.Certificate.SharedKeys.v26443, maskMove20), (EN.Certificate.SharedKeys.v28074, maskMove54), (EN.Certificate.SharedKeys.v28108, maskMove23), (EN.Certificate.SharedKeys.v28169, maskMove44), (EN.Certificate.SharedKeys.v28235, maskMove24), (EN.Certificate.SharedKeys.v27465, maskMove55), (EN.Certificate.SharedKeys.v27726, maskMove27), (EN.Certificate.SharedKeys.v28346, maskMove46), (EN.Certificate.SharedKeys.v28412, maskMove28), (EN.Certificate.SharedKeys.v28688, maskMove56), (EN.Certificate.SharedKeys.v28754, maskMove31), (EN.Certificate.SharedKeys.v28820, maskMove48), (EN.Certificate.SharedKeys.v28898, maskMove32)]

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
  replayPatternAt 4 ⟨694, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-186993) 67108864, #[(⟨6, 694, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6821, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05069, maskMove0), (EN.Certificate.SharedKeys.v17929, maskMove57), (EN.Certificate.SharedKeys.v18127, maskMove5), (EN.Certificate.SharedKeys.v18457, maskMove35), (EN.Certificate.SharedKeys.v18865, maskMove6), (EN.Certificate.SharedKeys.v21822, maskMove50), (EN.Certificate.SharedKeys.v21958, maskMove7), (EN.Certificate.SharedKeys.v22522, maskMove36), (EN.Certificate.SharedKeys.v22578, maskMove8), (EN.Certificate.SharedKeys.v25620, maskMove58), (EN.Certificate.SharedKeys.v25668, maskMove13), (EN.Certificate.SharedKeys.v25838, maskMove39), (EN.Certificate.SharedKeys.v25875, maskMove14), (EN.Certificate.SharedKeys.v25982, maskMove52), (EN.Certificate.SharedKeys.v26027, maskMove15), (EN.Certificate.SharedKeys.v26718, maskMove40), (EN.Certificate.SharedKeys.v26784, maskMove16), (EN.Certificate.SharedKeys.v25978, maskMove59), (EN.Certificate.SharedKeys.v26527, maskMove21), (EN.Certificate.SharedKeys.v26096, maskMove43), (EN.Certificate.SharedKeys.v26637, maskMove22), (EN.Certificate.SharedKeys.v28074, maskMove54), (EN.Certificate.SharedKeys.v28108, maskMove23), (EN.Certificate.SharedKeys.v28169, maskMove44), (EN.Certificate.SharedKeys.v28235, maskMove24), (EN.Certificate.SharedKeys.v28457, maskMove60), (EN.Certificate.SharedKeys.v28512, maskMove29), (EN.Certificate.SharedKeys.v28567, maskMove47), (EN.Certificate.SharedKeys.v28633, maskMove30), (EN.Certificate.SharedKeys.v28688, maskMove56), (EN.Certificate.SharedKeys.v28754, maskMove31), (EN.Certificate.SharedKeys.v28820, maskMove48), (EN.Certificate.SharedKeys.v28898, maskMove32)]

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
  replayPatternAt 4 ⟨694, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-3038259) 67108864, #[(⟨6, 694, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6826, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05068, maskMove0), (EN.Certificate.SharedKeys.v17991, maskMove61), (EN.Certificate.SharedKeys.v18216, maskMove9), (EN.Certificate.SharedKeys.v22050, maskMove37), (EN.Certificate.SharedKeys.v22181, maskMove10), (EN.Certificate.SharedKeys.v18938, maskMove51), (EN.Certificate.SharedKeys.v19053, maskMove11), (EN.Certificate.SharedKeys.v22678, maskMove38), (EN.Certificate.SharedKeys.v22754, maskMove12), (EN.Certificate.SharedKeys.v25620, maskMove58), (EN.Certificate.SharedKeys.v25668, maskMove13), (EN.Certificate.SharedKeys.v25838, maskMove39), (EN.Certificate.SharedKeys.v25875, maskMove14), (EN.Certificate.SharedKeys.v25982, maskMove52), (EN.Certificate.SharedKeys.v26027, maskMove15), (EN.Certificate.SharedKeys.v26718, maskMove40), (EN.Certificate.SharedKeys.v26784, maskMove16), (EN.Certificate.SharedKeys.v27398, maskMove62), (EN.Certificate.SharedKeys.v27419, maskMove25), (EN.Certificate.SharedKeys.v28256, maskMove45), (EN.Certificate.SharedKeys.v28287, maskMove26), (EN.Certificate.SharedKeys.v27465, maskMove55), (EN.Certificate.SharedKeys.v27726, maskMove27), (EN.Certificate.SharedKeys.v28346, maskMove46), (EN.Certificate.SharedKeys.v28412, maskMove28), (EN.Certificate.SharedKeys.v28457, maskMove60), (EN.Certificate.SharedKeys.v28512, maskMove29), (EN.Certificate.SharedKeys.v28567, maskMove47), (EN.Certificate.SharedKeys.v28633, maskMove30), (EN.Certificate.SharedKeys.v28688, maskMove56), (EN.Certificate.SharedKeys.v28754, maskMove31), (EN.Certificate.SharedKeys.v28820, maskMove48), (EN.Certificate.SharedKeys.v28898, maskMove32)]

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
  replayPatternAt 4 ⟨694, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (159765) 4194304, #[(⟨6, 694, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39524, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05067, maskMove0), (EN.Certificate.SharedKeys.v21797, maskMove63), (EN.Certificate.SharedKeys.v24159, maskMove17), (EN.Certificate.SharedKeys.v22175, maskMove41), (EN.Certificate.SharedKeys.v24225, maskMove18), (EN.Certificate.SharedKeys.v24480, maskMove53), (EN.Certificate.SharedKeys.v24711, maskMove19), (EN.Certificate.SharedKeys.v25762, maskMove42), (EN.Certificate.SharedKeys.v26443, maskMove20), (EN.Certificate.SharedKeys.v25978, maskMove59), (EN.Certificate.SharedKeys.v26527, maskMove21), (EN.Certificate.SharedKeys.v26096, maskMove43), (EN.Certificate.SharedKeys.v26637, maskMove22), (EN.Certificate.SharedKeys.v28074, maskMove54), (EN.Certificate.SharedKeys.v28108, maskMove23), (EN.Certificate.SharedKeys.v28169, maskMove44), (EN.Certificate.SharedKeys.v28235, maskMove24), (EN.Certificate.SharedKeys.v27398, maskMove62), (EN.Certificate.SharedKeys.v27419, maskMove25), (EN.Certificate.SharedKeys.v28256, maskMove45), (EN.Certificate.SharedKeys.v28287, maskMove26), (EN.Certificate.SharedKeys.v27465, maskMove55), (EN.Certificate.SharedKeys.v27726, maskMove27), (EN.Certificate.SharedKeys.v28346, maskMove46), (EN.Certificate.SharedKeys.v28412, maskMove28), (EN.Certificate.SharedKeys.v28457, maskMove60), (EN.Certificate.SharedKeys.v28512, maskMove29), (EN.Certificate.SharedKeys.v28567, maskMove47), (EN.Certificate.SharedKeys.v28633, maskMove30), (EN.Certificate.SharedKeys.v28688, maskMove56), (EN.Certificate.SharedKeys.v28754, maskMove31), (EN.Certificate.SharedKeys.v28820, maskMove48), (EN.Certificate.SharedKeys.v28898, maskMove32)]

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
  replayPatternAt 1 ⟨7, (0, 1), (0, 2), #[1, 0, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-5580175) 67108864, #[(⟨3, 7, 0, 1, #[1, 0, 1]⟩, 1), (⟨3, 7, 0, 1, #[2, 0, 1]⟩, -1), (⟨4, 15, 0, 1, #[1, 0, 1, 0]⟩, -1), (⟨4, 31, 0, 1, #[1, 1, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[1, 0, 1, 0]⟩, -1), (⟨4, 63, 0, 1, #[1, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00107, maskMove64), (EN.Certificate.SharedKeys.v00320, maskMove65), (EN.Certificate.SharedKeys.v00563, maskMove66), (EN.Certificate.SharedKeys.v00566, maskMove67), (EN.Certificate.SharedKeys.v00709, maskMove68)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 2), #[1, 0, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-1055513) 67108864, #[(⟨3, 7, 0, 1, #[1, 0, 1]⟩, 1), (⟨3, 7, 0, 1, #[1, 0, 2]⟩, -1), (⟨4, 15, 0, 3, #[1, 1, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[1, 1, 0, 0]⟩, -1), (⟨4, 31, 1, 3, #[0, 1, 1, 0]⟩, -1), (⟨4, 63, 0, 1, #[1, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00102, maskMove64), (EN.Certificate.SharedKeys.v00389, maskMove69), (EN.Certificate.SharedKeys.v00566, maskMove67), (EN.Certificate.SharedKeys.v00647, maskMove70), (EN.Certificate.SharedKeys.v00709, maskMove68)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 2), #[1, 0, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-3247937) 33554432, #[(⟨3, 7, 0, 1, #[1, 0, 1]⟩, 1), (⟨3, 7, 0, 1, #[1, 1, 1]⟩, -1), (⟨4, 15, 0, 3, #[0, 1, 1, 0]⟩, -1), (⟨4, 31, 0, 1, #[1, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 3, #[0, 1, 1, 0]⟩, -1), (⟨4, 63, 0, 1, #[1, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00104, maskMove64), (EN.Certificate.SharedKeys.v00376, maskMove71), (EN.Certificate.SharedKeys.v00563, maskMove66), (EN.Certificate.SharedKeys.v00647, maskMove70), (EN.Certificate.SharedKeys.v00709, maskMove68)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-245783) 33554432, #[(⟨4, 15, 0, 3, #[0, 1, 0, 1]⟩, 1), (⟨4, 15, 0, 3, #[0, 2, 0, 1]⟩, -1), (⟨5, 59, 0, 1, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 0, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 0, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 6, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 187, 0, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 191, 0, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00380, maskMove65), (EN.Certificate.SharedKeys.v01137, maskMove72), (EN.Certificate.SharedKeys.v01510, maskMove73), (EN.Certificate.SharedKeys.v02097, maskMove74), (EN.Certificate.SharedKeys.v02335, maskMove75), (EN.Certificate.SharedKeys.v02604, maskMove76), (EN.Certificate.SharedKeys.v02894, maskMove77), (EN.Certificate.SharedKeys.v03204, maskMove78), (EN.Certificate.SharedKeys.v03450, maskMove79)]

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
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-234621) 4194304, #[(⟨4, 15, 0, 3, #[0, 1, 0, 1]⟩, 1), (⟨4, 15, 0, 3, #[0, 1, 0, 2]⟩, -1), (⟨5, 185, 4, 7, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 207, 0, 6, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 6, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 221, 3, 6, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00375, maskMove65), (EN.Certificate.SharedKeys.v02009, maskMove80), (EN.Certificate.SharedKeys.v02470, maskMove81), (EN.Certificate.SharedKeys.v02604, maskMove76), (EN.Certificate.SharedKeys.v02894, maskMove77), (EN.Certificate.SharedKeys.v02742, maskMove82), (EN.Certificate.SharedKeys.v03004, maskMove83), (EN.Certificate.SharedKeys.v03204, maskMove78), (EN.Certificate.SharedKeys.v03450, maskMove79)]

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
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-2931121) 67108864, #[(⟨4, 15, 0, 3, #[0, 1, 0, 1]⟩, 1), (⟨4, 15, 0, 3, #[1, 1, 0, 1]⟩, -1), (⟨5, 31, 0, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 63, 0, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 207, 0, 6, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 6, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 63, 1, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 191, 0, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00390, maskMove65), (EN.Certificate.SharedKeys.v00933, maskMove84), (EN.Certificate.SharedKeys.v01510, maskMove73), (EN.Certificate.SharedKeys.v01585, maskMove85), (EN.Certificate.SharedKeys.v02335, maskMove75), (EN.Certificate.SharedKeys.v02470, maskMove81), (EN.Certificate.SharedKeys.v02894, maskMove77), (EN.Certificate.SharedKeys.v03004, maskMove83), (EN.Certificate.SharedKeys.v03450, maskMove79)]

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
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-958751) 67108864, #[(⟨4, 15, 0, 3, #[0, 1, 0, 1]⟩, 1), (⟨4, 15, 0, 3, #[0, 1, 1, 1]⟩, -1), (⟨5, 59, 1, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 187, 0, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 221, 3, 6, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 63, 1, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 191, 0, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00377, maskMove65), (EN.Certificate.SharedKeys.v01209, maskMove86), (EN.Certificate.SharedKeys.v01585, maskMove85), (EN.Certificate.SharedKeys.v02097, maskMove74), (EN.Certificate.SharedKeys.v02335, maskMove75), (EN.Certificate.SharedKeys.v02742, maskMove82), (EN.Certificate.SharedKeys.v03004, maskMove83), (EN.Certificate.SharedKeys.v03204, maskMove78), (EN.Certificate.SharedKeys.v03450, maskMove79)]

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
  replayPatternAt 3 ⟨185, (1, 2), (2, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (14393) 2097152, #[(⟨5, 185, 4, 7, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 185, 4, 7, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 694, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1780, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5875, 6, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 9, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 9, 12, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02000, maskMove87), (EN.Certificate.SharedKeys.v05079, maskMove88), (EN.Certificate.SharedKeys.v06345, maskMove89), (EN.Certificate.SharedKeys.v07121, maskMove90), (EN.Certificate.SharedKeys.v08835, maskMove91), (EN.Certificate.SharedKeys.v08607, maskMove92), (EN.Certificate.SharedKeys.v09152, maskMove93), (EN.Certificate.SharedKeys.v11998, maskMove94), (EN.Certificate.SharedKeys.v12128, maskMove95), (EN.Certificate.SharedKeys.v09526, maskMove96), (EN.Certificate.SharedKeys.v12534, maskMove97), (EN.Certificate.SharedKeys.v09839, maskMove98), (EN.Certificate.SharedKeys.v12626, maskMove99), (EN.Certificate.SharedKeys.v12792, maskMove100), (EN.Certificate.SharedKeys.v13020, maskMove101), (EN.Certificate.SharedKeys.v13101, maskMove102), (EN.Certificate.SharedKeys.v13379, maskMove103)]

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
  replayPatternAt 3 ⟨185, (1, 2), (2, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-1316025) 67108864, #[(⟨5, 185, 4, 7, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 185, 4, 7, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 633, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1788, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 7, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 6, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5907, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 9, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 9, 12, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02009, maskMove87), (EN.Certificate.SharedKeys.v04552, maskMove104), (EN.Certificate.SharedKeys.v06186, maskMove105), (EN.Certificate.SharedKeys.v06345, maskMove89), (EN.Certificate.SharedKeys.v08835, maskMove91), (EN.Certificate.SharedKeys.v06378, maskMove106), (EN.Certificate.SharedKeys.v08882, maskMove107), (EN.Certificate.SharedKeys.v09152, maskMove93), (EN.Certificate.SharedKeys.v12128, maskMove95), (EN.Certificate.SharedKeys.v12307, maskMove108), (EN.Certificate.SharedKeys.v12357, maskMove109), (EN.Certificate.SharedKeys.v12534, maskMove97), (EN.Certificate.SharedKeys.v12626, maskMove99), (EN.Certificate.SharedKeys.v12574, maskMove110), (EN.Certificate.SharedKeys.v12718, maskMove111), (EN.Certificate.SharedKeys.v13020, maskMove101), (EN.Certificate.SharedKeys.v13379, maskMove103)]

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
  replayPatternAt 3 ⟨185, (1, 2), (2, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-443403) 16777216, #[(⟨5, 185, 4, 7, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 185, 4, 7, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 663, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5873, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 7, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 6, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 926, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 9, 12, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02004, maskMove87), (EN.Certificate.SharedKeys.v04813, maskMove112), (EN.Certificate.SharedKeys.v06186, maskMove105), (EN.Certificate.SharedKeys.v07121, maskMove90), (EN.Certificate.SharedKeys.v08835, maskMove91), (EN.Certificate.SharedKeys.v07170, maskMove113), (EN.Certificate.SharedKeys.v08882, maskMove107), (EN.Certificate.SharedKeys.v11998, maskMove94), (EN.Certificate.SharedKeys.v12128, maskMove95), (EN.Certificate.SharedKeys.v07243, maskMove114), (EN.Certificate.SharedKeys.v12357, maskMove109), (EN.Certificate.SharedKeys.v09839, maskMove98), (EN.Certificate.SharedKeys.v12626, maskMove99), (EN.Certificate.SharedKeys.v09961, maskMove115), (EN.Certificate.SharedKeys.v12718, maskMove111), (EN.Certificate.SharedKeys.v13101, maskMove102), (EN.Certificate.SharedKeys.v13379, maskMove103)]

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

end EN.Certificate.ReplayDegreeRows.Rows04880
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04896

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
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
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
  witness := ⟨#[2, 1, 5, 0, 4, 3], #[3, 1, 0, 5, 4, 2]⟩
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
  source := 19049
  destination := 1881
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 19065
  destination := 5941
  witness := ⟨#[2, 1, 0, 5, 4, 3], #[2, 1, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 19305
  destination := 1885
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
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
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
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
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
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
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 3
  source := 599
  destination := 221
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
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
  source := 123
  destination := 123
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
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
  source := 2171
  destination := 695
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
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
  source := 8315
  destination := 701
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
  source := 10363
  destination := 1751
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
  source := 16507
  destination := 761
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
  source := 18555
  destination := 1781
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
  source := 24699
  destination := 1883
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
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
  source := 26747
  destination := 1917
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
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
  source := 8299
  destination := 694
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 8555
  destination := 761
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 10347
  destination := 1749
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 10603
  destination := 1781
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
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
  source := 24939
  destination := 1883
  witness := ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩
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
  source := 26987
  destination := 1917
  witness := ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 363
  destination := 123
  witness := ⟨#[1, 0, 2, 5, 3, 4], #[1, 0, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 2411
  destination := 695
  witness := ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩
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
  source := 18795
  destination := 1751
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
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
  source := 18539
  destination := 1749
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 16491
  destination := 694
  witness := ⟨#[2, 0, 3, 5, 1, 4], #[1, 4, 0, 2, 5, 3]⟩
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
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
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
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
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
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨185, (1, 2), (2, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-3379823) 67108864, #[(⟨5, 185, 4, 7, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 185, 4, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 694, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1780, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1788, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5873, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 7, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 6, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5941, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 9, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 9, 12, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01999, maskMove0), (EN.Certificate.SharedKeys.v05139, maskMove1), (EN.Certificate.SharedKeys.v06378, maskMove2), (EN.Certificate.SharedKeys.v07170, maskMove3), (EN.Certificate.SharedKeys.v08882, maskMove4), (EN.Certificate.SharedKeys.v08607, maskMove5), (EN.Certificate.SharedKeys.v09152, maskMove6), (EN.Certificate.SharedKeys.v11998, maskMove7), (EN.Certificate.SharedKeys.v12128, maskMove8), (EN.Certificate.SharedKeys.v09582, maskMove9), (EN.Certificate.SharedKeys.v12574, maskMove10), (EN.Certificate.SharedKeys.v09961, maskMove11), (EN.Certificate.SharedKeys.v12718, maskMove12), (EN.Certificate.SharedKeys.v12792, maskMove13), (EN.Certificate.SharedKeys.v13020, maskMove14), (EN.Certificate.SharedKeys.v13101, maskMove15), (EN.Certificate.SharedKeys.v13379, maskMove16)]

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
  replayPatternAt 3 ⟨185, (1, 2), (2, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-2959499) 67108864, #[(⟨5, 185, 4, 7, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 185, 4, 7, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 760, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5941, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 9, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 9, 12, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01998, maskMove0), (EN.Certificate.SharedKeys.v06048, maskMove17), (EN.Certificate.SharedKeys.v12307, maskMove18), (EN.Certificate.SharedKeys.v07243, maskMove19), (EN.Certificate.SharedKeys.v12357, maskMove20), (EN.Certificate.SharedKeys.v09526, maskMove21), (EN.Certificate.SharedKeys.v12534, maskMove22), (EN.Certificate.SharedKeys.v09839, maskMove23), (EN.Certificate.SharedKeys.v12626, maskMove24), (EN.Certificate.SharedKeys.v09582, maskMove9), (EN.Certificate.SharedKeys.v12574, maskMove10), (EN.Certificate.SharedKeys.v09961, maskMove11), (EN.Certificate.SharedKeys.v12718, maskMove12), (EN.Certificate.SharedKeys.v12792, maskMove13), (EN.Certificate.SharedKeys.v13020, maskMove14), (EN.Certificate.SharedKeys.v13101, maskMove15), (EN.Certificate.SharedKeys.v13379, maskMove16)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (3903511) 33554432, #[(⟨4, 15, 0, 1, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 1, #[1, 0, 1, 0]⟩, -1), (⟨5, 31, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 0, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 207, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 2, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00320, maskMove25), (EN.Certificate.SharedKeys.v00896, maskMove26), (EN.Certificate.SharedKeys.v01468, maskMove27), (EN.Certificate.SharedKeys.v01472, maskMove28), (EN.Certificate.SharedKeys.v02298, maskMove29), (EN.Certificate.SharedKeys.v02450, maskMove30), (EN.Certificate.SharedKeys.v02841, maskMove31), (EN.Certificate.SharedKeys.v02850, maskMove32), (EN.Certificate.SharedKeys.v03359, maskMove33)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (100311) 2097152, #[(⟨4, 15, 0, 1, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 1, #[0, 0, 2, 0]⟩, -1), (⟨5, 59, 0, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 2, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00311, maskMove25), (EN.Certificate.SharedKeys.v01130, maskMove34), (EN.Certificate.SharedKeys.v01472, maskMove28), (EN.Certificate.SharedKeys.v02055, maskMove35), (EN.Certificate.SharedKeys.v02298, maskMove29), (EN.Certificate.SharedKeys.v02596, maskMove36), (EN.Certificate.SharedKeys.v02850, maskMove32), (EN.Certificate.SharedKeys.v03113, maskMove37), (EN.Certificate.SharedKeys.v03359, maskMove33)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (116369) 33554432, #[(⟨4, 15, 0, 1, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 1, #[0, 1, 1, 0]⟩, -1), (⟨5, 59, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 2, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00314, maskMove25), (EN.Certificate.SharedKeys.v01126, maskMove38), (EN.Certificate.SharedKeys.v01468, maskMove27), (EN.Certificate.SharedKeys.v02055, maskMove35), (EN.Certificate.SharedKeys.v02298, maskMove29), (EN.Certificate.SharedKeys.v02587, maskMove39), (EN.Certificate.SharedKeys.v02841, maskMove31), (EN.Certificate.SharedKeys.v03113, maskMove37), (EN.Certificate.SharedKeys.v03359, maskMove33)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 2), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-5368535) 67108864, #[(⟨4, 15, 0, 1, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 1, #[0, 0, 1, 1]⟩, -1), (⟨5, 185, 4, 5, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 207, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 2, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00309, maskMove25), (EN.Certificate.SharedKeys.v01978, maskMove40), (EN.Certificate.SharedKeys.v02450, maskMove30), (EN.Certificate.SharedKeys.v02587, maskMove39), (EN.Certificate.SharedKeys.v02841, maskMove31), (EN.Certificate.SharedKeys.v02596, maskMove36), (EN.Certificate.SharedKeys.v02850, maskMove32), (EN.Certificate.SharedKeys.v03113, maskMove37), (EN.Certificate.SharedKeys.v03359, maskMove33)]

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
  replayPatternAt 3 ⟨59, (0, 1), (0, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-278047) 16777216, #[(⟨5, 59, 0, 1, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 59, 0, 1, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 123, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 759, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 761, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1915, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 5, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 5, 6, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01137, maskMove41), (EN.Certificate.SharedKeys.v03975, maskMove42), (EN.Certificate.SharedKeys.v04261, maskMove43), (EN.Certificate.SharedKeys.v05222, maskMove44), (EN.Certificate.SharedKeys.v05890, maskMove45), (EN.Certificate.SharedKeys.v05508, maskMove46), (EN.Certificate.SharedKeys.v06420, maskMove47), (EN.Certificate.SharedKeys.v08352, maskMove48), (EN.Certificate.SharedKeys.v08923, maskMove49), (EN.Certificate.SharedKeys.v06095, maskMove50), (EN.Certificate.SharedKeys.v06446, maskMove51), (EN.Certificate.SharedKeys.v08685, maskMove52), (EN.Certificate.SharedKeys.v08943, maskMove53), (EN.Certificate.SharedKeys.v09634, maskMove54), (EN.Certificate.SharedKeys.v10236, maskMove55), (EN.Certificate.SharedKeys.v10630, maskMove56), (EN.Certificate.SharedKeys.v10879, maskMove57)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 1), (0, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (2173483) 67108864, #[(⟨5, 59, 0, 1, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 59, 0, 1, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 694, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1749, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 0, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1915, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 5, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 5, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 5, 6, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01125, maskMove41), (EN.Certificate.SharedKeys.v05078, maskMove58), (EN.Certificate.SharedKeys.v05508, maskMove46), (EN.Certificate.SharedKeys.v06078, maskMove59), (EN.Certificate.SharedKeys.v06420, maskMove47), (EN.Certificate.SharedKeys.v08236, maskMove60), (EN.Certificate.SharedKeys.v08352, maskMove48), (EN.Certificate.SharedKeys.v08665, maskMove61), (EN.Certificate.SharedKeys.v08923, maskMove49), (EN.Certificate.SharedKeys.v09523, maskMove62), (EN.Certificate.SharedKeys.v09634, maskMove54), (EN.Certificate.SharedKeys.v09647, maskMove63), (EN.Certificate.SharedKeys.v10236, maskMove55), (EN.Certificate.SharedKeys.v10361, maskMove64), (EN.Certificate.SharedKeys.v10630, maskMove56), (EN.Certificate.SharedKeys.v10643, maskMove65), (EN.Certificate.SharedKeys.v10879, maskMove57)]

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
  replayPatternAt 3 ⟨59, (0, 1), (0, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-11101) 16777216, #[(⟨5, 59, 0, 1, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 59, 0, 1, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 123, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 247, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 761, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 759, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 0, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1915, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 5, 6, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01132, maskMove41), (EN.Certificate.SharedKeys.v03987, maskMove66), (EN.Certificate.SharedKeys.v04261, maskMove43), (EN.Certificate.SharedKeys.v05242, maskMove67), (EN.Certificate.SharedKeys.v05890, maskMove45), (EN.Certificate.SharedKeys.v06078, maskMove59), (EN.Certificate.SharedKeys.v06420, maskMove47), (EN.Certificate.SharedKeys.v08665, maskMove61), (EN.Certificate.SharedKeys.v08923, maskMove49), (EN.Certificate.SharedKeys.v05526, maskMove68), (EN.Certificate.SharedKeys.v06446, maskMove51), (EN.Certificate.SharedKeys.v08365, maskMove69), (EN.Certificate.SharedKeys.v08943, maskMove53), (EN.Certificate.SharedKeys.v09647, maskMove63), (EN.Certificate.SharedKeys.v10236, maskMove55), (EN.Certificate.SharedKeys.v10643, maskMove65), (EN.Certificate.SharedKeys.v10879, maskMove57)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 1), (0, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (721677) 33554432, #[(⟨5, 59, 0, 1, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 59, 0, 1, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 691, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 759, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 5, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 5, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 5, 6, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01128, maskMove41), (EN.Certificate.SharedKeys.v04911, maskMove70), (EN.Certificate.SharedKeys.v05222, maskMove44), (EN.Certificate.SharedKeys.v05242, maskMove67), (EN.Certificate.SharedKeys.v05890, maskMove45), (EN.Certificate.SharedKeys.v08236, maskMove60), (EN.Certificate.SharedKeys.v08352, maskMove48), (EN.Certificate.SharedKeys.v08665, maskMove61), (EN.Certificate.SharedKeys.v08923, maskMove49), (EN.Certificate.SharedKeys.v08247, maskMove71), (EN.Certificate.SharedKeys.v08685, maskMove52), (EN.Certificate.SharedKeys.v08365, maskMove69), (EN.Certificate.SharedKeys.v08943, maskMove53), (EN.Certificate.SharedKeys.v10361, maskMove64), (EN.Certificate.SharedKeys.v10630, maskMove56), (EN.Certificate.SharedKeys.v10643, maskMove65), (EN.Certificate.SharedKeys.v10879, maskMove57)]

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
  replayPatternAt 3 ⟨59, (0, 1), (0, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-1167257) 33554432, #[(⟨5, 59, 0, 1, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 59, 0, 1, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 694, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 761, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 0, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1915, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1749, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 5, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 5, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 5, 6, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01124, maskMove41), (EN.Certificate.SharedKeys.v05102, maskMove72), (EN.Certificate.SharedKeys.v06095, maskMove50), (EN.Certificate.SharedKeys.v05526, maskMove68), (EN.Certificate.SharedKeys.v06446, maskMove51), (EN.Certificate.SharedKeys.v08247, maskMove71), (EN.Certificate.SharedKeys.v08685, maskMove52), (EN.Certificate.SharedKeys.v08365, maskMove69), (EN.Certificate.SharedKeys.v08943, maskMove53), (EN.Certificate.SharedKeys.v09523, maskMove62), (EN.Certificate.SharedKeys.v09634, maskMove54), (EN.Certificate.SharedKeys.v09647, maskMove63), (EN.Certificate.SharedKeys.v10236, maskMove55), (EN.Certificate.SharedKeys.v10361, maskMove64), (EN.Certificate.SharedKeys.v10630, maskMove56), (EN.Certificate.SharedKeys.v10643, maskMove65), (EN.Certificate.SharedKeys.v10879, maskMove57)]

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
  replayPatternAt 4 ⟨694, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-2222215) 67108864, #[(⟨6, 694, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2422, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2937, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05079, maskMove73), (EN.Certificate.SharedKeys.v16283, maskMove74), (EN.Certificate.SharedKeys.v16934, maskMove75), (EN.Certificate.SharedKeys.v17033, maskMove76), (EN.Certificate.SharedKeys.v18514, maskMove77), (EN.Certificate.SharedKeys.v18120, maskMove78), (EN.Certificate.SharedKeys.v18860, maskMove79), (EN.Certificate.SharedKeys.v21959, maskMove80), (EN.Certificate.SharedKeys.v22580, maskMove81), (EN.Certificate.SharedKeys.v18218, maskMove82), (EN.Certificate.SharedKeys.v22183, maskMove83), (EN.Certificate.SharedKeys.v19055, maskMove84), (EN.Certificate.SharedKeys.v22756, maskMove85), (EN.Certificate.SharedKeys.v25670, maskMove86), (EN.Certificate.SharedKeys.v25876, maskMove87), (EN.Certificate.SharedKeys.v26029, maskMove88), (EN.Certificate.SharedKeys.v26785, maskMove89), (EN.Certificate.SharedKeys.v24161, maskMove90), (EN.Certificate.SharedKeys.v24228, maskMove91), (EN.Certificate.SharedKeys.v24714, maskMove92), (EN.Certificate.SharedKeys.v26446, maskMove93), (EN.Certificate.SharedKeys.v26522, maskMove94), (EN.Certificate.SharedKeys.v26632, maskMove95), (EN.Certificate.SharedKeys.v28109, maskMove96), (EN.Certificate.SharedKeys.v28236, maskMove97), (EN.Certificate.SharedKeys.v27422, maskMove98), (EN.Certificate.SharedKeys.v28288, maskMove99), (EN.Certificate.SharedKeys.v27729, maskMove100), (EN.Certificate.SharedKeys.v28413, maskMove101), (EN.Certificate.SharedKeys.v28513, maskMove102), (EN.Certificate.SharedKeys.v28634, maskMove103), (EN.Certificate.SharedKeys.v28755, maskMove104), (EN.Certificate.SharedKeys.v28899, maskMove105)]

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
  replayPatternAt 4 ⟨694, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-804917) 67108864, #[(⟨6, 694, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2546, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6890, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05078, maskMove73), (EN.Certificate.SharedKeys.v16428, maskMove106), (EN.Certificate.SharedKeys.v16934, maskMove75), (EN.Certificate.SharedKeys.v18387, maskMove107), (EN.Certificate.SharedKeys.v18514, maskMove77), (EN.Certificate.SharedKeys.v18453, maskMove108), (EN.Certificate.SharedKeys.v18860, maskMove79), (EN.Certificate.SharedKeys.v22523, maskMove109), (EN.Certificate.SharedKeys.v22580, maskMove81), (EN.Certificate.SharedKeys.v22051, maskMove110), (EN.Certificate.SharedKeys.v22183, maskMove83), (EN.Certificate.SharedKeys.v22679, maskMove111), (EN.Certificate.SharedKeys.v22756, maskMove85), (EN.Certificate.SharedKeys.v25839, maskMove112), (EN.Certificate.SharedKeys.v25876, maskMove87), (EN.Certificate.SharedKeys.v26719, maskMove113), (EN.Certificate.SharedKeys.v26785, maskMove89), (EN.Certificate.SharedKeys.v22176, maskMove114), (EN.Certificate.SharedKeys.v24228, maskMove91), (EN.Certificate.SharedKeys.v25764, maskMove115), (EN.Certificate.SharedKeys.v26446, maskMove93), (EN.Certificate.SharedKeys.v26087, maskMove116), (EN.Certificate.SharedKeys.v26632, maskMove95), (EN.Certificate.SharedKeys.v28170, maskMove117), (EN.Certificate.SharedKeys.v28236, maskMove97), (EN.Certificate.SharedKeys.v28257, maskMove118), (EN.Certificate.SharedKeys.v28288, maskMove99), (EN.Certificate.SharedKeys.v28347, maskMove119), (EN.Certificate.SharedKeys.v28413, maskMove101), (EN.Certificate.SharedKeys.v28568, maskMove120), (EN.Certificate.SharedKeys.v28634, maskMove103), (EN.Certificate.SharedKeys.v28821, maskMove121), (EN.Certificate.SharedKeys.v28899, maskMove105)]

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
  replayPatternAt 4 ⟨694, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-1513557) 67108864, #[(⟨6, 694, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2859, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2937, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6890, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05077, maskMove73), (EN.Certificate.SharedKeys.v16698, maskMove122), (EN.Certificate.SharedKeys.v17033, maskMove76), (EN.Certificate.SharedKeys.v18387, maskMove107), (EN.Certificate.SharedKeys.v18514, maskMove77), (EN.Certificate.SharedKeys.v21823, maskMove123), (EN.Certificate.SharedKeys.v21959, maskMove80), (EN.Certificate.SharedKeys.v22523, maskMove109), (EN.Certificate.SharedKeys.v22580, maskMove81), (EN.Certificate.SharedKeys.v18939, maskMove124), (EN.Certificate.SharedKeys.v19055, maskMove84), (EN.Certificate.SharedKeys.v22679, maskMove111), (EN.Certificate.SharedKeys.v22756, maskMove85), (EN.Certificate.SharedKeys.v25983, maskMove125), (EN.Certificate.SharedKeys.v26029, maskMove88), (EN.Certificate.SharedKeys.v26719, maskMove113), (EN.Certificate.SharedKeys.v26785, maskMove89), (EN.Certificate.SharedKeys.v24485, maskMove126), (EN.Certificate.SharedKeys.v24714, maskMove92), (EN.Certificate.SharedKeys.v25764, maskMove115), (EN.Certificate.SharedKeys.v26446, maskMove93), (EN.Certificate.SharedKeys.v28075, maskMove127), (EN.Certificate.SharedKeys.v28109, maskMove96), (EN.Certificate.SharedKeys.v28170, maskMove117), (EN.Certificate.SharedKeys.v28236, maskMove97), (EN.Certificate.SharedKeys.v27470, maskMove128), (EN.Certificate.SharedKeys.v27729, maskMove100), (EN.Certificate.SharedKeys.v28347, maskMove119), (EN.Certificate.SharedKeys.v28413, maskMove101), (EN.Certificate.SharedKeys.v28689, maskMove129), (EN.Certificate.SharedKeys.v28755, maskMove104), (EN.Certificate.SharedKeys.v28821, maskMove121), (EN.Certificate.SharedKeys.v28899, maskMove105)]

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
  replayPatternAt 4 ⟨694, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (16745) 4194304, #[(⟨6, 694, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6821, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05076, maskMove73), (EN.Certificate.SharedKeys.v17925, maskMove130), (EN.Certificate.SharedKeys.v18120, maskMove78), (EN.Certificate.SharedKeys.v18453, maskMove108), (EN.Certificate.SharedKeys.v18860, maskMove79), (EN.Certificate.SharedKeys.v21823, maskMove123), (EN.Certificate.SharedKeys.v21959, maskMove80), (EN.Certificate.SharedKeys.v22523, maskMove109), (EN.Certificate.SharedKeys.v22580, maskMove81), (EN.Certificate.SharedKeys.v25621, maskMove131), (EN.Certificate.SharedKeys.v25670, maskMove86), (EN.Certificate.SharedKeys.v25839, maskMove112), (EN.Certificate.SharedKeys.v25876, maskMove87), (EN.Certificate.SharedKeys.v25983, maskMove125), (EN.Certificate.SharedKeys.v26029, maskMove88), (EN.Certificate.SharedKeys.v26719, maskMove113), (EN.Certificate.SharedKeys.v26785, maskMove89), (EN.Certificate.SharedKeys.v25971, maskMove132), (EN.Certificate.SharedKeys.v26522, maskMove94), (EN.Certificate.SharedKeys.v26087, maskMove116), (EN.Certificate.SharedKeys.v26632, maskMove95), (EN.Certificate.SharedKeys.v28075, maskMove127), (EN.Certificate.SharedKeys.v28109, maskMove96), (EN.Certificate.SharedKeys.v28170, maskMove117), (EN.Certificate.SharedKeys.v28236, maskMove97), (EN.Certificate.SharedKeys.v28458, maskMove133), (EN.Certificate.SharedKeys.v28513, maskMove102), (EN.Certificate.SharedKeys.v28568, maskMove120), (EN.Certificate.SharedKeys.v28634, maskMove103), (EN.Certificate.SharedKeys.v28689, maskMove129), (EN.Certificate.SharedKeys.v28755, maskMove104), (EN.Certificate.SharedKeys.v28821, maskMove121), (EN.Certificate.SharedKeys.v28899, maskMove105)]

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
  replayPatternAt 4 ⟨694, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-1044447) 67108864, #[(⟨6, 694, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6826, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05075, maskMove73), (EN.Certificate.SharedKeys.v17992, maskMove134), (EN.Certificate.SharedKeys.v18218, maskMove82), (EN.Certificate.SharedKeys.v22051, maskMove110), (EN.Certificate.SharedKeys.v22183, maskMove83), (EN.Certificate.SharedKeys.v18939, maskMove124), (EN.Certificate.SharedKeys.v19055, maskMove84), (EN.Certificate.SharedKeys.v22679, maskMove111), (EN.Certificate.SharedKeys.v22756, maskMove85), (EN.Certificate.SharedKeys.v25621, maskMove131), (EN.Certificate.SharedKeys.v25670, maskMove86), (EN.Certificate.SharedKeys.v25839, maskMove112), (EN.Certificate.SharedKeys.v25876, maskMove87), (EN.Certificate.SharedKeys.v25983, maskMove125), (EN.Certificate.SharedKeys.v26029, maskMove88), (EN.Certificate.SharedKeys.v26719, maskMove113), (EN.Certificate.SharedKeys.v26785, maskMove89), (EN.Certificate.SharedKeys.v27400, maskMove135), (EN.Certificate.SharedKeys.v27422, maskMove98), (EN.Certificate.SharedKeys.v28257, maskMove118), (EN.Certificate.SharedKeys.v28288, maskMove99), (EN.Certificate.SharedKeys.v27470, maskMove128), (EN.Certificate.SharedKeys.v27729, maskMove100), (EN.Certificate.SharedKeys.v28347, maskMove119), (EN.Certificate.SharedKeys.v28413, maskMove101), (EN.Certificate.SharedKeys.v28458, maskMove133), (EN.Certificate.SharedKeys.v28513, maskMove102), (EN.Certificate.SharedKeys.v28568, maskMove120), (EN.Certificate.SharedKeys.v28634, maskMove103), (EN.Certificate.SharedKeys.v28689, maskMove129), (EN.Certificate.SharedKeys.v28755, maskMove104), (EN.Certificate.SharedKeys.v28821, maskMove121), (EN.Certificate.SharedKeys.v28899, maskMove105)]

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

end EN.Certificate.ReplayDegreeRows.Rows04896
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04912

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
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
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
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 3
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 3
  source := 95
  destination := 63
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 3
  source := 287
  destination := 63
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 3
  source := 351
  destination := 191
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 3
  source := 543
  destination := 207
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 3
  source := 607
  destination := 223
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 3
  source := 799
  destination := 223
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 3
  source := 863
  destination := 255
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 3
  source := 87
  destination := 59
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 3
  source := 343
  destination := 187
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 3
  source := 599
  destination := 221
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 3
  source := 855
  destination := 254
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 3
  source := 279
  destination := 59
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 3
  source := 791
  destination := 221
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 3
  source := 535
  destination := 185
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 3
  source := 59
  destination := 59
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 4
  source := 123
  destination := 123
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 4
  source := 379
  destination := 247
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 4
  source := 2171
  destination := 695
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 4
  source := 2427
  destination := 759
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 4
  source := 8315
  destination := 701
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 8571
  destination := 763
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 4
  source := 10363
  destination := 1751
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 4
  source := 10619
  destination := 1783
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 16507
  destination := 761
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 16763
  destination := 763
  witness := ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 18555
  destination := 1781
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 18811
  destination := 1783
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 24699
  destination := 1883
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 24955
  destination := 1915
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 26747
  destination := 1917
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 27003
  destination := 1919
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 8299
  destination := 694
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 8555
  destination := 761
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 10347
  destination := 1749
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 10603
  destination := 1781
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 24683
  destination := 1881
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 24939
  destination := 1883
  witness := ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 26731
  destination := 1916
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 26987
  destination := 1917
  witness := ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 363
  destination := 123
  witness := ⟨#[1, 0, 2, 5, 3, 4], #[1, 0, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 2411
  destination := 695
  witness := ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 16747
  destination := 701
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 18795
  destination := 1751
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 2155
  destination := 691
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 18539
  destination := 1749
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 16491
  destination := 694
  witness := ⟨#[2, 0, 3, 5, 1, 4], #[1, 4, 0, 2, 5, 3]⟩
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
  source := 3414
  destination := 2546
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 19798
  destination := 6890
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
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
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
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
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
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
  source := 18774
  destination := 2859
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 5
  source := 149846
  destination := 39526
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 5
  source := 543062
  destination := 7089
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 5
  source := 674134
  destination := 43889
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 5
  source := 133462
  destination := 6821
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 5
  source := 657750
  destination := 43814
  witness := ⟨#[0, 5, 2, 3, 1, 6, 4], #[0, 4, 2, 3, 6, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 5
  source := 526678
  destination := 6826
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 5
  source := 1050966
  destination := 39524
  witness := ⟨#[3, 1, 2, 4, 5, 0, 6], #[5, 1, 2, 0, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (495631) 16777216, #[(⟨6, 694, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39524, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05074, maskMove0), (EN.Certificate.SharedKeys.v21798, maskMove1), (EN.Certificate.SharedKeys.v24161, maskMove2), (EN.Certificate.SharedKeys.v22176, maskMove3), (EN.Certificate.SharedKeys.v24228, maskMove4), (EN.Certificate.SharedKeys.v24485, maskMove5), (EN.Certificate.SharedKeys.v24714, maskMove6), (EN.Certificate.SharedKeys.v25764, maskMove7), (EN.Certificate.SharedKeys.v26446, maskMove8), (EN.Certificate.SharedKeys.v25971, maskMove9), (EN.Certificate.SharedKeys.v26522, maskMove10), (EN.Certificate.SharedKeys.v26087, maskMove11), (EN.Certificate.SharedKeys.v26632, maskMove12), (EN.Certificate.SharedKeys.v28075, maskMove13), (EN.Certificate.SharedKeys.v28109, maskMove14), (EN.Certificate.SharedKeys.v28170, maskMove15), (EN.Certificate.SharedKeys.v28236, maskMove16), (EN.Certificate.SharedKeys.v27400, maskMove17), (EN.Certificate.SharedKeys.v27422, maskMove18), (EN.Certificate.SharedKeys.v28257, maskMove19), (EN.Certificate.SharedKeys.v28288, maskMove20), (EN.Certificate.SharedKeys.v27470, maskMove21), (EN.Certificate.SharedKeys.v27729, maskMove22), (EN.Certificate.SharedKeys.v28347, maskMove23), (EN.Certificate.SharedKeys.v28413, maskMove24), (EN.Certificate.SharedKeys.v28458, maskMove25), (EN.Certificate.SharedKeys.v28513, maskMove26), (EN.Certificate.SharedKeys.v28568, maskMove27), (EN.Certificate.SharedKeys.v28634, maskMove28), (EN.Certificate.SharedKeys.v28689, maskMove29), (EN.Certificate.SharedKeys.v28755, maskMove30), (EN.Certificate.SharedKeys.v28821, maskMove31), (EN.Certificate.SharedKeys.v28899, maskMove32)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 3), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-562823) 33554432, #[(⟨4, 15, 0, 2, #[0, 1, 0, 0]⟩, 1), (⟨4, 15, 0, 2, #[1, 1, 0, 0]⟩, -1), (⟨5, 31, 0, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00354, maskMove33), (EN.Certificate.SharedKeys.v00914, maskMove34), (EN.Certificate.SharedKeys.v01490, maskMove35), (EN.Certificate.SharedKeys.v01563, maskMove36), (EN.Certificate.SharedKeys.v02315, maskMove37), (EN.Certificate.SharedKeys.v02440, maskMove38), (EN.Certificate.SharedKeys.v02829, maskMove39), (EN.Certificate.SharedKeys.v02946, maskMove40), (EN.Certificate.SharedKeys.v03378, maskMove41)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 3), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-2256907) 67108864, #[(⟨4, 15, 0, 2, #[0, 1, 0, 0]⟩, 1), (⟨4, 15, 0, 2, #[0, 2, 0, 0]⟩, -1), (⟨5, 59, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00344, maskMove33), (EN.Certificate.SharedKeys.v01151, maskMove42), (EN.Certificate.SharedKeys.v01490, maskMove35), (EN.Certificate.SharedKeys.v02075, maskMove43), (EN.Certificate.SharedKeys.v02315, maskMove37), (EN.Certificate.SharedKeys.v02575, maskMove44), (EN.Certificate.SharedKeys.v02829, maskMove39), (EN.Certificate.SharedKeys.v03132, maskMove45), (EN.Certificate.SharedKeys.v03378, maskMove41)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 3), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-2770503) 67108864, #[(⟨4, 15, 0, 2, #[0, 1, 0, 0]⟩, 1), (⟨4, 15, 0, 2, #[0, 1, 1, 0]⟩, -1), (⟨5, 59, 1, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00341, maskMove33), (EN.Certificate.SharedKeys.v01189, maskMove46), (EN.Certificate.SharedKeys.v01563, maskMove36), (EN.Certificate.SharedKeys.v02075, maskMove43), (EN.Certificate.SharedKeys.v02315, maskMove37), (EN.Certificate.SharedKeys.v02642, maskMove47), (EN.Certificate.SharedKeys.v02946, maskMove40), (EN.Certificate.SharedKeys.v03132, maskMove45), (EN.Certificate.SharedKeys.v03378, maskMove41)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 3), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (2189601) 67108864, #[(⟨4, 15, 0, 2, #[0, 1, 0, 0]⟩, 1), (⟨4, 15, 0, 2, #[0, 1, 0, 1]⟩, -1), (⟨5, 185, 0, 4, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 207, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00339, maskMove33), (EN.Certificate.SharedKeys.v01870, maskMove48), (EN.Certificate.SharedKeys.v02440, maskMove38), (EN.Certificate.SharedKeys.v02575, maskMove44), (EN.Certificate.SharedKeys.v02829, maskMove39), (EN.Certificate.SharedKeys.v02642, maskMove47), (EN.Certificate.SharedKeys.v02946, maskMove40), (EN.Certificate.SharedKeys.v03132, maskMove45), (EN.Certificate.SharedKeys.v03378, maskMove41)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-121889) 8388608, #[(⟨5, 59, 0, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 59, 0, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 123, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 759, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 761, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1915, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 5, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 5, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01158, maskMove49), (EN.Certificate.SharedKeys.v03982, maskMove50), (EN.Certificate.SharedKeys.v04268, maskMove51), (EN.Certificate.SharedKeys.v05236, maskMove52), (EN.Certificate.SharedKeys.v05897, maskMove53), (EN.Certificate.SharedKeys.v05515, maskMove54), (EN.Certificate.SharedKeys.v06427, maskMove55), (EN.Certificate.SharedKeys.v08359, maskMove56), (EN.Certificate.SharedKeys.v08930, maskMove57), (EN.Certificate.SharedKeys.v06088, maskMove58), (EN.Certificate.SharedKeys.v06439, maskMove59), (EN.Certificate.SharedKeys.v08692, maskMove60), (EN.Certificate.SharedKeys.v08950, maskMove61), (EN.Certificate.SharedKeys.v09627, maskMove62), (EN.Certificate.SharedKeys.v10229, maskMove63), (EN.Certificate.SharedKeys.v10637, maskMove64), (EN.Certificate.SharedKeys.v10886, maskMove65)]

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
  replayPatternAt 3 ⟨59, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-637847) 33554432, #[(⟨5, 59, 0, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 59, 0, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 694, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1749, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1915, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 5, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 5, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 5, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 5, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01146, maskMove49), (EN.Certificate.SharedKeys.v05085, maskMove66), (EN.Certificate.SharedKeys.v05515, maskMove54), (EN.Certificate.SharedKeys.v06084, maskMove67), (EN.Certificate.SharedKeys.v06427, maskMove55), (EN.Certificate.SharedKeys.v08241, maskMove68), (EN.Certificate.SharedKeys.v08359, maskMove56), (EN.Certificate.SharedKeys.v08672, maskMove69), (EN.Certificate.SharedKeys.v08930, maskMove57), (EN.Certificate.SharedKeys.v09516, maskMove70), (EN.Certificate.SharedKeys.v09627, maskMove62), (EN.Certificate.SharedKeys.v09640, maskMove71), (EN.Certificate.SharedKeys.v10229, maskMove63), (EN.Certificate.SharedKeys.v10368, maskMove72), (EN.Certificate.SharedKeys.v10637, maskMove64), (EN.Certificate.SharedKeys.v10650, maskMove73), (EN.Certificate.SharedKeys.v10886, maskMove65)]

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
  replayPatternAt 3 ⟨59, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-297465) 33554432, #[(⟨5, 59, 0, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 59, 0, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 123, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 247, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 761, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 759, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1915, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 5, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 5, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01153, maskMove49), (EN.Certificate.SharedKeys.v03993, maskMove74), (EN.Certificate.SharedKeys.v04268, maskMove51), (EN.Certificate.SharedKeys.v05249, maskMove75), (EN.Certificate.SharedKeys.v05897, maskMove53), (EN.Certificate.SharedKeys.v06084, maskMove67), (EN.Certificate.SharedKeys.v06427, maskMove55), (EN.Certificate.SharedKeys.v08672, maskMove69), (EN.Certificate.SharedKeys.v08930, maskMove57), (EN.Certificate.SharedKeys.v05519, maskMove76), (EN.Certificate.SharedKeys.v06439, maskMove59), (EN.Certificate.SharedKeys.v08372, maskMove77), (EN.Certificate.SharedKeys.v08950, maskMove61), (EN.Certificate.SharedKeys.v09640, maskMove71), (EN.Certificate.SharedKeys.v10229, maskMove63), (EN.Certificate.SharedKeys.v10650, maskMove73), (EN.Certificate.SharedKeys.v10886, maskMove65)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-349159) 33554432, #[(⟨5, 59, 0, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 59, 0, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 691, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 759, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 5, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 5, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 5, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 5, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01149, maskMove49), (EN.Certificate.SharedKeys.v04916, maskMove78), (EN.Certificate.SharedKeys.v05236, maskMove52), (EN.Certificate.SharedKeys.v05249, maskMove75), (EN.Certificate.SharedKeys.v05897, maskMove53), (EN.Certificate.SharedKeys.v08241, maskMove68), (EN.Certificate.SharedKeys.v08359, maskMove56), (EN.Certificate.SharedKeys.v08672, maskMove69), (EN.Certificate.SharedKeys.v08930, maskMove57), (EN.Certificate.SharedKeys.v08254, maskMove79), (EN.Certificate.SharedKeys.v08692, maskMove60), (EN.Certificate.SharedKeys.v08372, maskMove77), (EN.Certificate.SharedKeys.v08950, maskMove61), (EN.Certificate.SharedKeys.v10368, maskMove72), (EN.Certificate.SharedKeys.v10637, maskMove64), (EN.Certificate.SharedKeys.v10650, maskMove73), (EN.Certificate.SharedKeys.v10886, maskMove65)]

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
  replayPatternAt 3 ⟨59, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-27895) 16777216, #[(⟨5, 59, 0, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 59, 0, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 694, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 761, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1915, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1749, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 5, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 5, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 5, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 5, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01145, maskMove49), (EN.Certificate.SharedKeys.v05088, maskMove80), (EN.Certificate.SharedKeys.v06088, maskMove58), (EN.Certificate.SharedKeys.v05519, maskMove76), (EN.Certificate.SharedKeys.v06439, maskMove59), (EN.Certificate.SharedKeys.v08254, maskMove79), (EN.Certificate.SharedKeys.v08692, maskMove60), (EN.Certificate.SharedKeys.v08372, maskMove77), (EN.Certificate.SharedKeys.v08950, maskMove61), (EN.Certificate.SharedKeys.v09516, maskMove70), (EN.Certificate.SharedKeys.v09627, maskMove62), (EN.Certificate.SharedKeys.v09640, maskMove71), (EN.Certificate.SharedKeys.v10229, maskMove63), (EN.Certificate.SharedKeys.v10368, maskMove72), (EN.Certificate.SharedKeys.v10637, maskMove64), (EN.Certificate.SharedKeys.v10650, maskMove73), (EN.Certificate.SharedKeys.v10886, maskMove65)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-5391085) 67108864, #[(⟨6, 694, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2422, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2937, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05086, maskMove0), (EN.Certificate.SharedKeys.v16284, maskMove81), (EN.Certificate.SharedKeys.v16936, maskMove82), (EN.Certificate.SharedKeys.v17034, maskMove83), (EN.Certificate.SharedKeys.v18515, maskMove84), (EN.Certificate.SharedKeys.v18129, maskMove85), (EN.Certificate.SharedKeys.v18867, maskMove86), (EN.Certificate.SharedKeys.v21960, maskMove87), (EN.Certificate.SharedKeys.v22581, maskMove88), (EN.Certificate.SharedKeys.v18219, maskMove89), (EN.Certificate.SharedKeys.v22184, maskMove90), (EN.Certificate.SharedKeys.v19056, maskMove91), (EN.Certificate.SharedKeys.v22757, maskMove92), (EN.Certificate.SharedKeys.v25671, maskMove93), (EN.Certificate.SharedKeys.v25877, maskMove94), (EN.Certificate.SharedKeys.v26030, maskMove95), (EN.Certificate.SharedKeys.v26786, maskMove96), (EN.Certificate.SharedKeys.v24160, maskMove2), (EN.Certificate.SharedKeys.v24227, maskMove4), (EN.Certificate.SharedKeys.v24713, maskMove6), (EN.Certificate.SharedKeys.v26445, maskMove8), (EN.Certificate.SharedKeys.v26528, maskMove10), (EN.Certificate.SharedKeys.v26638, maskMove12), (EN.Certificate.SharedKeys.v28110, maskMove14), (EN.Certificate.SharedKeys.v28237, maskMove16), (EN.Certificate.SharedKeys.v27421, maskMove18), (EN.Certificate.SharedKeys.v28289, maskMove20), (EN.Certificate.SharedKeys.v27728, maskMove22), (EN.Certificate.SharedKeys.v28414, maskMove24), (EN.Certificate.SharedKeys.v28514, maskMove26), (EN.Certificate.SharedKeys.v28635, maskMove28), (EN.Certificate.SharedKeys.v28756, maskMove30), (EN.Certificate.SharedKeys.v28900, maskMove32)]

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
  replayPatternAt 4 ⟨694, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-139315) 2097152, #[(⟨6, 694, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2546, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6890, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05085, maskMove0), (EN.Certificate.SharedKeys.v16429, maskMove97), (EN.Certificate.SharedKeys.v16936, maskMove82), (EN.Certificate.SharedKeys.v18388, maskMove98), (EN.Certificate.SharedKeys.v18515, maskMove84), (EN.Certificate.SharedKeys.v18458, maskMove99), (EN.Certificate.SharedKeys.v18867, maskMove86), (EN.Certificate.SharedKeys.v22524, maskMove100), (EN.Certificate.SharedKeys.v22581, maskMove88), (EN.Certificate.SharedKeys.v22052, maskMove101), (EN.Certificate.SharedKeys.v22184, maskMove90), (EN.Certificate.SharedKeys.v22680, maskMove102), (EN.Certificate.SharedKeys.v22757, maskMove92), (EN.Certificate.SharedKeys.v25840, maskMove103), (EN.Certificate.SharedKeys.v25877, maskMove94), (EN.Certificate.SharedKeys.v26720, maskMove104), (EN.Certificate.SharedKeys.v26786, maskMove96), (EN.Certificate.SharedKeys.v22168, maskMove3), (EN.Certificate.SharedKeys.v24227, maskMove4), (EN.Certificate.SharedKeys.v25763, maskMove7), (EN.Certificate.SharedKeys.v26445, maskMove8), (EN.Certificate.SharedKeys.v26092, maskMove11), (EN.Certificate.SharedKeys.v26638, maskMove12), (EN.Certificate.SharedKeys.v28171, maskMove15), (EN.Certificate.SharedKeys.v28237, maskMove16), (EN.Certificate.SharedKeys.v28258, maskMove19), (EN.Certificate.SharedKeys.v28289, maskMove20), (EN.Certificate.SharedKeys.v28348, maskMove23), (EN.Certificate.SharedKeys.v28414, maskMove24), (EN.Certificate.SharedKeys.v28569, maskMove27), (EN.Certificate.SharedKeys.v28635, maskMove28), (EN.Certificate.SharedKeys.v28822, maskMove31), (EN.Certificate.SharedKeys.v28900, maskMove32)]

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
  replayPatternAt 4 ⟨694, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (1945747) 33554432, #[(⟨6, 694, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2859, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2937, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6890, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05084, maskMove0), (EN.Certificate.SharedKeys.v16699, maskMove105), (EN.Certificate.SharedKeys.v17034, maskMove83), (EN.Certificate.SharedKeys.v18388, maskMove98), (EN.Certificate.SharedKeys.v18515, maskMove84), (EN.Certificate.SharedKeys.v21824, maskMove106), (EN.Certificate.SharedKeys.v21960, maskMove87), (EN.Certificate.SharedKeys.v22524, maskMove100), (EN.Certificate.SharedKeys.v22581, maskMove88), (EN.Certificate.SharedKeys.v18940, maskMove107), (EN.Certificate.SharedKeys.v19056, maskMove91), (EN.Certificate.SharedKeys.v22680, maskMove102), (EN.Certificate.SharedKeys.v22757, maskMove92), (EN.Certificate.SharedKeys.v25984, maskMove108), (EN.Certificate.SharedKeys.v26030, maskMove95), (EN.Certificate.SharedKeys.v26720, maskMove104), (EN.Certificate.SharedKeys.v26786, maskMove96), (EN.Certificate.SharedKeys.v24484, maskMove5), (EN.Certificate.SharedKeys.v24713, maskMove6), (EN.Certificate.SharedKeys.v25763, maskMove7), (EN.Certificate.SharedKeys.v26445, maskMove8), (EN.Certificate.SharedKeys.v28076, maskMove13), (EN.Certificate.SharedKeys.v28110, maskMove14), (EN.Certificate.SharedKeys.v28171, maskMove15), (EN.Certificate.SharedKeys.v28237, maskMove16), (EN.Certificate.SharedKeys.v27469, maskMove21), (EN.Certificate.SharedKeys.v27728, maskMove22), (EN.Certificate.SharedKeys.v28348, maskMove23), (EN.Certificate.SharedKeys.v28414, maskMove24), (EN.Certificate.SharedKeys.v28690, maskMove29), (EN.Certificate.SharedKeys.v28756, maskMove30), (EN.Certificate.SharedKeys.v28822, maskMove31), (EN.Certificate.SharedKeys.v28900, maskMove32)]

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
  replayPatternAt 4 ⟨694, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-98405) 67108864, #[(⟨6, 694, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6821, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05083, maskMove0), (EN.Certificate.SharedKeys.v17930, maskMove109), (EN.Certificate.SharedKeys.v18129, maskMove85), (EN.Certificate.SharedKeys.v18458, maskMove99), (EN.Certificate.SharedKeys.v18867, maskMove86), (EN.Certificate.SharedKeys.v21824, maskMove106), (EN.Certificate.SharedKeys.v21960, maskMove87), (EN.Certificate.SharedKeys.v22524, maskMove100), (EN.Certificate.SharedKeys.v22581, maskMove88), (EN.Certificate.SharedKeys.v25622, maskMove110), (EN.Certificate.SharedKeys.v25671, maskMove93), (EN.Certificate.SharedKeys.v25840, maskMove103), (EN.Certificate.SharedKeys.v25877, maskMove94), (EN.Certificate.SharedKeys.v25984, maskMove108), (EN.Certificate.SharedKeys.v26030, maskMove95), (EN.Certificate.SharedKeys.v26720, maskMove104), (EN.Certificate.SharedKeys.v26786, maskMove96), (EN.Certificate.SharedKeys.v25974, maskMove9), (EN.Certificate.SharedKeys.v26528, maskMove10), (EN.Certificate.SharedKeys.v26092, maskMove11), (EN.Certificate.SharedKeys.v26638, maskMove12), (EN.Certificate.SharedKeys.v28076, maskMove13), (EN.Certificate.SharedKeys.v28110, maskMove14), (EN.Certificate.SharedKeys.v28171, maskMove15), (EN.Certificate.SharedKeys.v28237, maskMove16), (EN.Certificate.SharedKeys.v28459, maskMove25), (EN.Certificate.SharedKeys.v28514, maskMove26), (EN.Certificate.SharedKeys.v28569, maskMove27), (EN.Certificate.SharedKeys.v28635, maskMove28), (EN.Certificate.SharedKeys.v28690, maskMove29), (EN.Certificate.SharedKeys.v28756, maskMove30), (EN.Certificate.SharedKeys.v28822, maskMove31), (EN.Certificate.SharedKeys.v28900, maskMove32)]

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
  replayPatternAt 4 ⟨694, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (215243) 16777216, #[(⟨6, 694, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6826, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05082, maskMove0), (EN.Certificate.SharedKeys.v17993, maskMove111), (EN.Certificate.SharedKeys.v18219, maskMove89), (EN.Certificate.SharedKeys.v22052, maskMove101), (EN.Certificate.SharedKeys.v22184, maskMove90), (EN.Certificate.SharedKeys.v18940, maskMove107), (EN.Certificate.SharedKeys.v19056, maskMove91), (EN.Certificate.SharedKeys.v22680, maskMove102), (EN.Certificate.SharedKeys.v22757, maskMove92), (EN.Certificate.SharedKeys.v25622, maskMove110), (EN.Certificate.SharedKeys.v25671, maskMove93), (EN.Certificate.SharedKeys.v25840, maskMove103), (EN.Certificate.SharedKeys.v25877, maskMove94), (EN.Certificate.SharedKeys.v25984, maskMove108), (EN.Certificate.SharedKeys.v26030, maskMove95), (EN.Certificate.SharedKeys.v26720, maskMove104), (EN.Certificate.SharedKeys.v26786, maskMove96), (EN.Certificate.SharedKeys.v27399, maskMove17), (EN.Certificate.SharedKeys.v27421, maskMove18), (EN.Certificate.SharedKeys.v28258, maskMove19), (EN.Certificate.SharedKeys.v28289, maskMove20), (EN.Certificate.SharedKeys.v27469, maskMove21), (EN.Certificate.SharedKeys.v27728, maskMove22), (EN.Certificate.SharedKeys.v28348, maskMove23), (EN.Certificate.SharedKeys.v28414, maskMove24), (EN.Certificate.SharedKeys.v28459, maskMove25), (EN.Certificate.SharedKeys.v28514, maskMove26), (EN.Certificate.SharedKeys.v28569, maskMove27), (EN.Certificate.SharedKeys.v28635, maskMove28), (EN.Certificate.SharedKeys.v28690, maskMove29), (EN.Certificate.SharedKeys.v28756, maskMove30), (EN.Certificate.SharedKeys.v28822, maskMove31), (EN.Certificate.SharedKeys.v28900, maskMove32)]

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
  replayPatternAt 4 ⟨694, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (178521) 67108864, #[(⟨6, 694, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39524, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05081, maskMove0), (EN.Certificate.SharedKeys.v21789, maskMove112), (EN.Certificate.SharedKeys.v24160, maskMove2), (EN.Certificate.SharedKeys.v22168, maskMove3), (EN.Certificate.SharedKeys.v24227, maskMove4), (EN.Certificate.SharedKeys.v24484, maskMove5), (EN.Certificate.SharedKeys.v24713, maskMove6), (EN.Certificate.SharedKeys.v25763, maskMove7), (EN.Certificate.SharedKeys.v26445, maskMove8), (EN.Certificate.SharedKeys.v25974, maskMove9), (EN.Certificate.SharedKeys.v26528, maskMove10), (EN.Certificate.SharedKeys.v26092, maskMove11), (EN.Certificate.SharedKeys.v26638, maskMove12), (EN.Certificate.SharedKeys.v28076, maskMove13), (EN.Certificate.SharedKeys.v28110, maskMove14), (EN.Certificate.SharedKeys.v28171, maskMove15), (EN.Certificate.SharedKeys.v28237, maskMove16), (EN.Certificate.SharedKeys.v27399, maskMove17), (EN.Certificate.SharedKeys.v27421, maskMove18), (EN.Certificate.SharedKeys.v28258, maskMove19), (EN.Certificate.SharedKeys.v28289, maskMove20), (EN.Certificate.SharedKeys.v27469, maskMove21), (EN.Certificate.SharedKeys.v27728, maskMove22), (EN.Certificate.SharedKeys.v28348, maskMove23), (EN.Certificate.SharedKeys.v28414, maskMove24), (EN.Certificate.SharedKeys.v28459, maskMove25), (EN.Certificate.SharedKeys.v28514, maskMove26), (EN.Certificate.SharedKeys.v28569, maskMove27), (EN.Certificate.SharedKeys.v28635, maskMove28), (EN.Certificate.SharedKeys.v28690, maskMove29), (EN.Certificate.SharedKeys.v28756, maskMove30), (EN.Certificate.SharedKeys.v28822, maskMove31), (EN.Certificate.SharedKeys.v28900, maskMove32)]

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

end EN.Certificate.ReplayDegreeRows.Rows04912
end
