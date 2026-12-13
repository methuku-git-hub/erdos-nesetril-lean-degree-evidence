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
public import ENReplay.Keys.P031
public import ENReplay.Keys.P037

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows04992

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
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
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
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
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
  witness := ⟨#[3, 1, 5, 0, 2, 4], #[3, 1, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 25209
  destination := 5941
  witness := ⟨#[2, 1, 5, 0, 4, 3], #[3, 1, 0, 5, 4, 2]⟩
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
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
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
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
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
  witness := ⟨#[2, 1, 0, 5, 4, 3], #[2, 1, 0, 5, 4, 3]⟩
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
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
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
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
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
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 3
  source := 95
  destination := 63
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 3
  source := 287
  destination := 63
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 3
  source := 351
  destination := 191
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 3
  source := 543
  destination := 207
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 3
  source := 799
  destination := 223
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 3
  source := 279
  destination := 59
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 3
  source := 791
  destination := 221
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 3
  source := 87
  destination := 59
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 3
  source := 599
  destination := 221
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 3
  source := 535
  destination := 185
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 3
  source := 59
  destination := 59
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 4
  source := 123
  destination := 123
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 4
  source := 379
  destination := 247
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 2171
  destination := 695
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 4
  source := 2427
  destination := 759
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 4
  source := 8315
  destination := 701
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 8571
  destination := 763
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 10363
  destination := 1751
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 10619
  destination := 1783
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 16507
  destination := 761
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 16763
  destination := 763
  witness := ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 18555
  destination := 1781
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 18811
  destination := 1783
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 24699
  destination := 1883
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 24955
  destination := 1915
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 26747
  destination := 1917
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 27003
  destination := 1919
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 8299
  destination := 694
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 8555
  destination := 761
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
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
  source := 10603
  destination := 1781
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 24683
  destination := 1881
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 24939
  destination := 1883
  witness := ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 26731
  destination := 1916
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 26987
  destination := 1917
  witness := ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 363
  destination := 123
  witness := ⟨#[1, 0, 2, 5, 3, 4], #[1, 0, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 2411
  destination := 695
  witness := ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 16747
  destination := 701
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 18795
  destination := 1751
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 2155
  destination := 691
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 18539
  destination := 1749
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 16491
  destination := 694
  witness := ⟨#[2, 0, 3, 5, 1, 4], #[1, 4, 0, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 694
  destination := 694
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 2422
  destination := 2422
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 3446
  destination := 2926
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 18806
  destination := 2937
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 19830
  destination := 6894
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 133494
  destination := 6830
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 134518
  destination := 7086
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 149878
  destination := 39534
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 150902
  destination := 39662
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 526710
  destination := 6841
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 527734
  destination := 39541
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 543094
  destination := 7093
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 544118
  destination := 39667
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 657782
  destination := 43821
  witness := ⟨#[0, 5, 1, 4, 2, 6, 3], #[0, 2, 4, 6, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 658806
  destination := 43885
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 674166
  destination := 43891
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 675190
  destination := 44013
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 5
  source := 1050998
  destination := 41954
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 5
  source := 1052022
  destination := 41958
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 5
  source := 1067382
  destination := 42221
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 5
  source := 1068406
  destination := 44006
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 5
  source := 1182070
  destination := 44008
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 5
  source := 1183094
  destination := 44010
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 5
  source := 1198454
  destination := 44461
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 5
  source := 1199478
  destination := 44463
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 5
  source := 1575286
  destination := 44339
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 5
  source := 1576310
  destination := 44467
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 5
  source := 1591670
  destination := 44403
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 5
  source := 1592694
  destination := 44471
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 5
  source := 1706358
  destination := 44473
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 5
  source := 1707382
  destination := 44475
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove115 : CheckedMaskMove where
  level := 5
  source := 1722742
  destination := 44477
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove116 : CheckedMaskMove where
  level := 5
  source := 1723766
  destination := 44479
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 2 ⟨15, (1, 2), (1, 2), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-544689) 33554432, #[(⟨4, 15, 3, 3, #[0, 0, 1, 1]⟩, 1), (⟨4, 15, 3, 3, #[0, 1, 1, 1]⟩, -1), (⟨5, 59, 1, 1, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 187, 4, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 254, 7, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 63, 4, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 191, 4, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 255, 7, 7, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00457, maskMove0), (EN.Certificate.SharedKeys.v01170, maskMove1), (EN.Certificate.SharedKeys.v01664, maskMove2), (EN.Certificate.SharedKeys.v02209, maskMove3), (EN.Certificate.SharedKeys.v02395, maskMove4), (EN.Certificate.SharedKeys.v02724, maskMove5), (EN.Certificate.SharedKeys.v03059, maskMove6), (EN.Certificate.SharedKeys.v03266, maskMove7), (EN.Certificate.SharedKeys.v03512, maskMove8)]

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
  replayPatternAt 3 ⟨185, (2, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-938701) 67108864, #[(⟨5, 185, 7, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 185, 7, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 694, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1780, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1788, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5873, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5950, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02017, maskMove9), (EN.Certificate.SharedKeys.v05114, maskMove10), (EN.Certificate.SharedKeys.v06366, maskMove11), (EN.Certificate.SharedKeys.v07194, maskMove12), (EN.Certificate.SharedKeys.v08905, maskMove13), (EN.Certificate.SharedKeys.v08600, maskMove14), (EN.Certificate.SharedKeys.v09145, maskMove15), (EN.Certificate.SharedKeys.v12010, maskMove16), (EN.Certificate.SharedKeys.v12134, maskMove17), (EN.Certificate.SharedKeys.v09580, maskMove18), (EN.Certificate.SharedKeys.v12572, maskMove19), (EN.Certificate.SharedKeys.v10014, maskMove20), (EN.Certificate.SharedKeys.v12740, maskMove21), (EN.Certificate.SharedKeys.v12828, maskMove22), (EN.Certificate.SharedKeys.v13026, maskMove23), (EN.Certificate.SharedKeys.v13137, maskMove24), (EN.Certificate.SharedKeys.v13385, maskMove25)]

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
  replayPatternAt 3 ⟨185, (2, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-133437) 16777216, #[(⟨5, 185, 7, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 185, 7, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 633, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1788, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5907, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5941, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02025, maskMove9), (EN.Certificate.SharedKeys.v04557, maskMove26), (EN.Certificate.SharedKeys.v06204, maskMove27), (EN.Certificate.SharedKeys.v06364, maskMove28), (EN.Certificate.SharedKeys.v08903, maskMove29), (EN.Certificate.SharedKeys.v06366, maskMove11), (EN.Certificate.SharedKeys.v08905, maskMove13), (EN.Certificate.SharedKeys.v09145, maskMove15), (EN.Certificate.SharedKeys.v12134, maskMove17), (EN.Certificate.SharedKeys.v12328, maskMove30), (EN.Certificate.SharedKeys.v12408, maskMove31), (EN.Certificate.SharedKeys.v12567, maskMove32), (EN.Certificate.SharedKeys.v12736, maskMove33), (EN.Certificate.SharedKeys.v12572, maskMove19), (EN.Certificate.SharedKeys.v12740, maskMove21), (EN.Certificate.SharedKeys.v13026, maskMove23), (EN.Certificate.SharedKeys.v13385, maskMove25)]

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
  replayPatternAt 3 ⟨185, (2, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-744351) 67108864, #[(⟨5, 185, 7, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 185, 7, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 663, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 923, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5873, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 926, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02021, maskMove9), (EN.Certificate.SharedKeys.v04849, maskMove34), (EN.Certificate.SharedKeys.v06204, maskMove27), (EN.Certificate.SharedKeys.v07191, maskMove35), (EN.Certificate.SharedKeys.v08903, maskMove29), (EN.Certificate.SharedKeys.v07194, maskMove12), (EN.Certificate.SharedKeys.v08905, maskMove13), (EN.Certificate.SharedKeys.v12010, maskMove16), (EN.Certificate.SharedKeys.v12134, maskMove17), (EN.Certificate.SharedKeys.v07294, maskMove36), (EN.Certificate.SharedKeys.v12408, maskMove31), (EN.Certificate.SharedKeys.v10010, maskMove37), (EN.Certificate.SharedKeys.v12736, maskMove33), (EN.Certificate.SharedKeys.v10014, maskMove20), (EN.Certificate.SharedKeys.v12740, maskMove21), (EN.Certificate.SharedKeys.v13137, maskMove24), (EN.Certificate.SharedKeys.v13385, maskMove25)]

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
  replayPatternAt 3 ⟨185, (2, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (65817) 33554432, #[(⟨5, 185, 7, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 185, 7, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 694, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1780, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1788, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5873, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02018, maskMove9), (EN.Certificate.SharedKeys.v05111, maskMove38), (EN.Certificate.SharedKeys.v06364, maskMove28), (EN.Certificate.SharedKeys.v07191, maskMove35), (EN.Certificate.SharedKeys.v08903, maskMove29), (EN.Certificate.SharedKeys.v08600, maskMove14), (EN.Certificate.SharedKeys.v09145, maskMove15), (EN.Certificate.SharedKeys.v12010, maskMove16), (EN.Certificate.SharedKeys.v12134, maskMove17), (EN.Certificate.SharedKeys.v09575, maskMove39), (EN.Certificate.SharedKeys.v12567, maskMove32), (EN.Certificate.SharedKeys.v10010, maskMove37), (EN.Certificate.SharedKeys.v12736, maskMove33), (EN.Certificate.SharedKeys.v12828, maskMove22), (EN.Certificate.SharedKeys.v13026, maskMove23), (EN.Certificate.SharedKeys.v13137, maskMove24), (EN.Certificate.SharedKeys.v13385, maskMove25)]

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
  replayPatternAt 3 ⟨185, (2, 3), (2, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-2467) 524288, #[(⟨5, 185, 7, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 185, 7, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 760, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5941, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02016, maskMove9), (EN.Certificate.SharedKeys.v06066, maskMove40), (EN.Certificate.SharedKeys.v12328, maskMove30), (EN.Certificate.SharedKeys.v07294, maskMove36), (EN.Certificate.SharedKeys.v12408, maskMove31), (EN.Certificate.SharedKeys.v09575, maskMove39), (EN.Certificate.SharedKeys.v12567, maskMove32), (EN.Certificate.SharedKeys.v10010, maskMove37), (EN.Certificate.SharedKeys.v12736, maskMove33), (EN.Certificate.SharedKeys.v09580, maskMove18), (EN.Certificate.SharedKeys.v12572, maskMove19), (EN.Certificate.SharedKeys.v10014, maskMove20), (EN.Certificate.SharedKeys.v12740, maskMove21), (EN.Certificate.SharedKeys.v12828, maskMove22), (EN.Certificate.SharedKeys.v13026, maskMove23), (EN.Certificate.SharedKeys.v13137, maskMove24), (EN.Certificate.SharedKeys.v13385, maskMove25)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 1), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-441875) 16777216, #[(⟨4, 15, 0, 0, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 0, #[1, 0, 1, 0]⟩, -1), (⟨5, 31, 0, 0, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 191, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 207, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00292, maskMove0), (EN.Certificate.SharedKeys.v00880, maskMove41), (EN.Certificate.SharedKeys.v01449, maskMove42), (EN.Certificate.SharedKeys.v01530, maskMove43), (EN.Certificate.SharedKeys.v02279, maskMove44), (EN.Certificate.SharedKeys.v02421, maskMove45), (EN.Certificate.SharedKeys.v02786, maskMove6), (EN.Certificate.SharedKeys.v02930, maskMove46), (EN.Certificate.SharedKeys.v03338, maskMove8)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 1), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-880619) 67108864, #[(⟨4, 15, 0, 0, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 0, #[0, 0, 2, 0]⟩, -1), (⟨5, 59, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00276, maskMove0), (EN.Certificate.SharedKeys.v01172, maskMove47), (EN.Certificate.SharedKeys.v01530, maskMove43), (EN.Certificate.SharedKeys.v02034, maskMove3), (EN.Certificate.SharedKeys.v02279, maskMove44), (EN.Certificate.SharedKeys.v02727, maskMove48), (EN.Certificate.SharedKeys.v02930, maskMove46), (EN.Certificate.SharedKeys.v03092, maskMove7), (EN.Certificate.SharedKeys.v03338, maskMove8)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 1), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (297797) 16777216, #[(⟨4, 15, 0, 0, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 0, #[0, 1, 1, 0]⟩, -1), (⟨5, 59, 0, 0, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00282, maskMove0), (EN.Certificate.SharedKeys.v01111, maskMove49), (EN.Certificate.SharedKeys.v01449, maskMove42), (EN.Certificate.SharedKeys.v02034, maskMove3), (EN.Certificate.SharedKeys.v02279, maskMove44), (EN.Certificate.SharedKeys.v02553, maskMove50), (EN.Certificate.SharedKeys.v02786, maskMove6), (EN.Certificate.SharedKeys.v03092, maskMove7), (EN.Certificate.SharedKeys.v03338, maskMove8)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 1), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (301697) 67108864, #[(⟨4, 15, 0, 0, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 0, #[0, 0, 1, 1]⟩, -1), (⟨5, 185, 4, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 207, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 3, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00274, maskMove0), (EN.Certificate.SharedKeys.v01957, maskMove51), (EN.Certificate.SharedKeys.v02421, maskMove45), (EN.Certificate.SharedKeys.v02553, maskMove50), (EN.Certificate.SharedKeys.v02786, maskMove6), (EN.Certificate.SharedKeys.v02727, maskMove48), (EN.Certificate.SharedKeys.v02930, maskMove46), (EN.Certificate.SharedKeys.v03092, maskMove7), (EN.Certificate.SharedKeys.v03338, maskMove8)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-652027) 67108864, #[(⟨5, 59, 1, 1, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 59, 1, 1, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 123, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 759, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 761, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1915, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01179, maskMove52), (EN.Certificate.SharedKeys.v04000, maskMove53), (EN.Certificate.SharedKeys.v04274, maskMove54), (EN.Certificate.SharedKeys.v05264, maskMove55), (EN.Certificate.SharedKeys.v05907, maskMove56), (EN.Certificate.SharedKeys.v05585, maskMove57), (EN.Certificate.SharedKeys.v06511, maskMove58), (EN.Certificate.SharedKeys.v08394, maskMove59), (EN.Certificate.SharedKeys.v08972, maskMove60), (EN.Certificate.SharedKeys.v06190, maskMove61), (EN.Certificate.SharedKeys.v06635, maskMove62), (EN.Certificate.SharedKeys.v08839, maskMove63), (EN.Certificate.SharedKeys.v09049, maskMove64), (EN.Certificate.SharedKeys.v09669, maskMove65), (EN.Certificate.SharedKeys.v10250, maskMove66), (EN.Certificate.SharedKeys.v10658, maskMove67), (EN.Certificate.SharedKeys.v10893, maskMove68)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (25641) 8388608, #[(⟨5, 59, 1, 1, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 59, 1, 1, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 694, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 761, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1749, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1915, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01167, maskMove52), (EN.Certificate.SharedKeys.v05113, maskMove69), (EN.Certificate.SharedKeys.v05585, maskMove57), (EN.Certificate.SharedKeys.v06109, maskMove70), (EN.Certificate.SharedKeys.v06511, maskMove58), (EN.Certificate.SharedKeys.v08231, maskMove71), (EN.Certificate.SharedKeys.v08394, maskMove59), (EN.Certificate.SharedKeys.v08714, maskMove72), (EN.Certificate.SharedKeys.v08972, maskMove60), (EN.Certificate.SharedKeys.v09577, maskMove73), (EN.Certificate.SharedKeys.v09669, maskMove65), (EN.Certificate.SharedKeys.v09734, maskMove74), (EN.Certificate.SharedKeys.v10250, maskMove66), (EN.Certificate.SharedKeys.v10375, maskMove75), (EN.Certificate.SharedKeys.v10658, maskMove67), (EN.Certificate.SharedKeys.v10706, maskMove76), (EN.Certificate.SharedKeys.v10893, maskMove68)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-57911) 16777216, #[(⟨5, 59, 1, 1, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 59, 1, 1, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 123, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 247, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 761, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 759, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1915, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01174, maskMove52), (EN.Certificate.SharedKeys.v04051, maskMove77), (EN.Certificate.SharedKeys.v04274, maskMove54), (EN.Certificate.SharedKeys.v05368, maskMove78), (EN.Certificate.SharedKeys.v05907, maskMove56), (EN.Certificate.SharedKeys.v06109, maskMove70), (EN.Certificate.SharedKeys.v06511, maskMove58), (EN.Certificate.SharedKeys.v08714, maskMove72), (EN.Certificate.SharedKeys.v08972, maskMove60), (EN.Certificate.SharedKeys.v05666, maskMove79), (EN.Certificate.SharedKeys.v06635, maskMove62), (EN.Certificate.SharedKeys.v08439, maskMove80), (EN.Certificate.SharedKeys.v09049, maskMove64), (EN.Certificate.SharedKeys.v09734, maskMove74), (EN.Certificate.SharedKeys.v10250, maskMove66), (EN.Certificate.SharedKeys.v10706, maskMove76), (EN.Certificate.SharedKeys.v10893, maskMove68)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-203983) 16777216, #[(⟨5, 59, 1, 1, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 59, 1, 1, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 691, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 759, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01170, maskMove52), (EN.Certificate.SharedKeys.v04906, maskMove81), (EN.Certificate.SharedKeys.v05264, maskMove55), (EN.Certificate.SharedKeys.v05368, maskMove78), (EN.Certificate.SharedKeys.v05907, maskMove56), (EN.Certificate.SharedKeys.v08231, maskMove71), (EN.Certificate.SharedKeys.v08394, maskMove59), (EN.Certificate.SharedKeys.v08714, maskMove72), (EN.Certificate.SharedKeys.v08972, maskMove60), (EN.Certificate.SharedKeys.v08297, maskMove82), (EN.Certificate.SharedKeys.v08839, maskMove63), (EN.Certificate.SharedKeys.v08439, maskMove80), (EN.Certificate.SharedKeys.v09049, maskMove64), (EN.Certificate.SharedKeys.v10375, maskMove75), (EN.Certificate.SharedKeys.v10658, maskMove67), (EN.Certificate.SharedKeys.v10706, maskMove76), (EN.Certificate.SharedKeys.v10893, maskMove68)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (64395) 8388608, #[(⟨5, 59, 1, 1, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 59, 1, 1, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 694, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 761, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1915, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1749, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01166, maskMove52), (EN.Certificate.SharedKeys.v05207, maskMove83), (EN.Certificate.SharedKeys.v06190, maskMove61), (EN.Certificate.SharedKeys.v05666, maskMove79), (EN.Certificate.SharedKeys.v06635, maskMove62), (EN.Certificate.SharedKeys.v08297, maskMove82), (EN.Certificate.SharedKeys.v08839, maskMove63), (EN.Certificate.SharedKeys.v08439, maskMove80), (EN.Certificate.SharedKeys.v09049, maskMove64), (EN.Certificate.SharedKeys.v09577, maskMove73), (EN.Certificate.SharedKeys.v09669, maskMove65), (EN.Certificate.SharedKeys.v09734, maskMove74), (EN.Certificate.SharedKeys.v10250, maskMove66), (EN.Certificate.SharedKeys.v10375, maskMove75), (EN.Certificate.SharedKeys.v10658, maskMove67), (EN.Certificate.SharedKeys.v10706, maskMove76), (EN.Certificate.SharedKeys.v10893, maskMove68)]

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
  replayPatternAt 4 ⟨694, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (68625) 16777216, #[(⟨6, 694, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2422, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2937, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05114, maskMove84), (EN.Certificate.SharedKeys.v16288, maskMove85), (EN.Certificate.SharedKeys.v16941, maskMove86), (EN.Certificate.SharedKeys.v17038, maskMove87), (EN.Certificate.SharedKeys.v18529, maskMove88), (EN.Certificate.SharedKeys.v18119, maskMove89), (EN.Certificate.SharedKeys.v18859, maskMove90), (EN.Certificate.SharedKeys.v21965, maskMove91), (EN.Certificate.SharedKeys.v22588, maskMove92), (EN.Certificate.SharedKeys.v18231, maskMove93), (EN.Certificate.SharedKeys.v22198, maskMove94), (EN.Certificate.SharedKeys.v19070, maskMove95), (EN.Certificate.SharedKeys.v22773, maskMove96), (EN.Certificate.SharedKeys.v25677, maskMove97), (EN.Certificate.SharedKeys.v25884, maskMove98), (EN.Certificate.SharedKeys.v26037, maskMove99), (EN.Certificate.SharedKeys.v26794, maskMove100), (EN.Certificate.SharedKeys.v24169, maskMove101), (EN.Certificate.SharedKeys.v24231, maskMove102), (EN.Certificate.SharedKeys.v24735, maskMove103), (EN.Certificate.SharedKeys.v26450, maskMove104), (EN.Certificate.SharedKeys.v26521, maskMove105), (EN.Certificate.SharedKeys.v26631, maskMove106), (EN.Certificate.SharedKeys.v28117, maskMove107), (EN.Certificate.SharedKeys.v28241, maskMove108), (EN.Certificate.SharedKeys.v27428, maskMove109), (EN.Certificate.SharedKeys.v28296, maskMove110), (EN.Certificate.SharedKeys.v27736, maskMove111), (EN.Certificate.SharedKeys.v28418, maskMove112), (EN.Certificate.SharedKeys.v28518, maskMove113), (EN.Certificate.SharedKeys.v28639, maskMove114), (EN.Certificate.SharedKeys.v28760, maskMove115), (EN.Certificate.SharedKeys.v28904, maskMove116)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04992
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05008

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
  source := 3414
  destination := 2546
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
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
  source := 134486
  destination := 6892
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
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
  source := 527702
  destination := 39537
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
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
  source := 658774
  destination := 43884
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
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
  source := 1051990
  destination := 39540
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1052022
  destination := 41958
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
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
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1183062
  destination := 43892
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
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
  source := 1576278
  destination := 44466
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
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
  source := 1707350
  destination := 44474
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
  source := 18774
  destination := 2859
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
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
  source := 149846
  destination := 39526
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 149878
  destination := 39534
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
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
  source := 674134
  destination := 43889
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 674166
  destination := 43891
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1067350
  destination := 42101
  witness := ⟨#[1, 3, 0, 6, 4, 2, 5], #[2, 0, 5, 1, 4, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1067382
  destination := 42221
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1198422
  destination := 44460
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1198454
  destination := 44461
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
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
  source := 1722710
  destination := 44476
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1722742
  destination := 44477
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 133462
  destination := 6821
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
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
  source := 657750
  destination := 43814
  witness := ⟨#[0, 4, 3, 2, 1, 6, 5], #[0, 4, 3, 2, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 657782
  destination := 43821
  witness := ⟨#[0, 5, 1, 4, 2, 6, 3], #[0, 2, 4, 6, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1182038
  destination := 43888
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1182070
  destination := 44008
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1706326
  destination := 44472
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1706358
  destination := 44473
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 526678
  destination := 6826
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 526710
  destination := 6841
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1575254
  destination := 44337
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1575286
  destination := 44339
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1050966
  destination := 39524
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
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
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 3
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 3
  source := 95
  destination := 63
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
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
  source := 351
  destination := 191
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 3
  source := 543
  destination := 207
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 3
  source := 607
  destination := 223
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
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
  source := 863
  destination := 255
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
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
  source := 343
  destination := 187
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 3
  source := 791
  destination := 221
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 3
  source := 855
  destination := 254
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 3
  source := 87
  destination := 59
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 3
  source := 599
  destination := 221
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 3
  source := 535
  destination := 185
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 3
  source := 59
  destination := 59
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 123
  destination := 123
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 379
  destination := 247
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 2171
  destination := 695
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 2427
  destination := 759
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 8315
  destination := 701
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 8571
  destination := 763
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 10363
  destination := 1751
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 10619
  destination := 1783
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 16507
  destination := 761
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 16763
  destination := 763
  witness := ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 18555
  destination := 1781
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 18811
  destination := 1783
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 24699
  destination := 1883
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 24955
  destination := 1915
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 26747
  destination := 1917
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 27003
  destination := 1919
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 8299
  destination := 694
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 8555
  destination := 761
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 10347
  destination := 1749
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 4
  source := 10603
  destination := 1781
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 4
  source := 24683
  destination := 1881
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 4
  source := 24939
  destination := 1883
  witness := ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 4
  source := 26731
  destination := 1916
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 4
  source := 26987
  destination := 1917
  witness := ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 4
  source := 363
  destination := 123
  witness := ⟨#[1, 0, 2, 5, 3, 4], #[1, 0, 2, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 4
  source := 2411
  destination := 695
  witness := ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 4
  source := 16747
  destination := 701
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 4
  source := 18795
  destination := 1751
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 4
  source := 2155
  destination := 691
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 4
  source := 18539
  destination := 1749
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 4
  source := 16491
  destination := 694
  witness := ⟨#[2, 0, 3, 5, 1, 4], #[1, 4, 0, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 5
  source := 2422
  destination := 2422
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 5
  source := 1052022
  destination := 41958
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 5
  source := 1068406
  destination := 44006
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 5
  source := 1575286
  destination := 44339
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove115 : CheckedMaskMove where
  level := 5
  source := 1591670
  destination := 44403
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-917033) 67108864, #[(⟨6, 694, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2546, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6890, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05113, maskMove0), (EN.Certificate.SharedKeys.v16431, maskMove1), (EN.Certificate.SharedKeys.v16941, maskMove2), (EN.Certificate.SharedKeys.v18394, maskMove3), (EN.Certificate.SharedKeys.v18529, maskMove4), (EN.Certificate.SharedKeys.v18452, maskMove5), (EN.Certificate.SharedKeys.v18859, maskMove6), (EN.Certificate.SharedKeys.v22531, maskMove7), (EN.Certificate.SharedKeys.v22588, maskMove8), (EN.Certificate.SharedKeys.v22057, maskMove9), (EN.Certificate.SharedKeys.v22198, maskMove10), (EN.Certificate.SharedKeys.v22685, maskMove11), (EN.Certificate.SharedKeys.v22773, maskMove12), (EN.Certificate.SharedKeys.v25838, maskMove13), (EN.Certificate.SharedKeys.v25884, maskMove14), (EN.Certificate.SharedKeys.v26728, maskMove15), (EN.Certificate.SharedKeys.v26794, maskMove16), (EN.Certificate.SharedKeys.v22178, maskMove17), (EN.Certificate.SharedKeys.v24231, maskMove18), (EN.Certificate.SharedKeys.v25773, maskMove19), (EN.Certificate.SharedKeys.v26450, maskMove20), (EN.Certificate.SharedKeys.v26085, maskMove21), (EN.Certificate.SharedKeys.v26631, maskMove22), (EN.Certificate.SharedKeys.v28175, maskMove23), (EN.Certificate.SharedKeys.v28241, maskMove24), (EN.Certificate.SharedKeys.v28265, maskMove25), (EN.Certificate.SharedKeys.v28296, maskMove26), (EN.Certificate.SharedKeys.v28352, maskMove27), (EN.Certificate.SharedKeys.v28418, maskMove28), (EN.Certificate.SharedKeys.v28573, maskMove29), (EN.Certificate.SharedKeys.v28639, maskMove30), (EN.Certificate.SharedKeys.v28826, maskMove31), (EN.Certificate.SharedKeys.v28904, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (4393) 8388608, #[(⟨6, 694, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2859, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2937, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6890, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05112, maskMove0), (EN.Certificate.SharedKeys.v16716, maskMove33), (EN.Certificate.SharedKeys.v17038, maskMove34), (EN.Certificate.SharedKeys.v18394, maskMove3), (EN.Certificate.SharedKeys.v18529, maskMove4), (EN.Certificate.SharedKeys.v21830, maskMove35), (EN.Certificate.SharedKeys.v21965, maskMove36), (EN.Certificate.SharedKeys.v22531, maskMove7), (EN.Certificate.SharedKeys.v22588, maskMove8), (EN.Certificate.SharedKeys.v18944, maskMove37), (EN.Certificate.SharedKeys.v19070, maskMove38), (EN.Certificate.SharedKeys.v22685, maskMove11), (EN.Certificate.SharedKeys.v22773, maskMove12), (EN.Certificate.SharedKeys.v25991, maskMove39), (EN.Certificate.SharedKeys.v26037, maskMove40), (EN.Certificate.SharedKeys.v26728, maskMove15), (EN.Certificate.SharedKeys.v26794, maskMove16), (EN.Certificate.SharedKeys.v24510, maskMove41), (EN.Certificate.SharedKeys.v24735, maskMove42), (EN.Certificate.SharedKeys.v25773, maskMove19), (EN.Certificate.SharedKeys.v26450, maskMove20), (EN.Certificate.SharedKeys.v28083, maskMove43), (EN.Certificate.SharedKeys.v28117, maskMove44), (EN.Certificate.SharedKeys.v28175, maskMove23), (EN.Certificate.SharedKeys.v28241, maskMove24), (EN.Certificate.SharedKeys.v27500, maskMove45), (EN.Certificate.SharedKeys.v27736, maskMove46), (EN.Certificate.SharedKeys.v28352, maskMove27), (EN.Certificate.SharedKeys.v28418, maskMove28), (EN.Certificate.SharedKeys.v28694, maskMove47), (EN.Certificate.SharedKeys.v28760, maskMove48), (EN.Certificate.SharedKeys.v28826, maskMove31), (EN.Certificate.SharedKeys.v28904, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-158469) 33554432, #[(⟨6, 694, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6821, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05111, maskMove0), (EN.Certificate.SharedKeys.v17924, maskMove49), (EN.Certificate.SharedKeys.v18119, maskMove50), (EN.Certificate.SharedKeys.v18452, maskMove5), (EN.Certificate.SharedKeys.v18859, maskMove6), (EN.Certificate.SharedKeys.v21830, maskMove35), (EN.Certificate.SharedKeys.v21965, maskMove36), (EN.Certificate.SharedKeys.v22531, maskMove7), (EN.Certificate.SharedKeys.v22588, maskMove8), (EN.Certificate.SharedKeys.v25620, maskMove51), (EN.Certificate.SharedKeys.v25677, maskMove52), (EN.Certificate.SharedKeys.v25838, maskMove13), (EN.Certificate.SharedKeys.v25884, maskMove14), (EN.Certificate.SharedKeys.v25991, maskMove39), (EN.Certificate.SharedKeys.v26037, maskMove40), (EN.Certificate.SharedKeys.v26728, maskMove15), (EN.Certificate.SharedKeys.v26794, maskMove16), (EN.Certificate.SharedKeys.v25969, maskMove53), (EN.Certificate.SharedKeys.v26521, maskMove54), (EN.Certificate.SharedKeys.v26085, maskMove21), (EN.Certificate.SharedKeys.v26631, maskMove22), (EN.Certificate.SharedKeys.v28083, maskMove43), (EN.Certificate.SharedKeys.v28117, maskMove44), (EN.Certificate.SharedKeys.v28175, maskMove23), (EN.Certificate.SharedKeys.v28241, maskMove24), (EN.Certificate.SharedKeys.v28463, maskMove55), (EN.Certificate.SharedKeys.v28518, maskMove56), (EN.Certificate.SharedKeys.v28573, maskMove29), (EN.Certificate.SharedKeys.v28639, maskMove30), (EN.Certificate.SharedKeys.v28694, maskMove47), (EN.Certificate.SharedKeys.v28760, maskMove48), (EN.Certificate.SharedKeys.v28826, maskMove31), (EN.Certificate.SharedKeys.v28904, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex3 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (281759) 67108864, #[(⟨6, 694, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6826, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05110, maskMove0), (EN.Certificate.SharedKeys.v17998, maskMove57), (EN.Certificate.SharedKeys.v18231, maskMove58), (EN.Certificate.SharedKeys.v22057, maskMove9), (EN.Certificate.SharedKeys.v22198, maskMove10), (EN.Certificate.SharedKeys.v18944, maskMove37), (EN.Certificate.SharedKeys.v19070, maskMove38), (EN.Certificate.SharedKeys.v22685, maskMove11), (EN.Certificate.SharedKeys.v22773, maskMove12), (EN.Certificate.SharedKeys.v25620, maskMove51), (EN.Certificate.SharedKeys.v25677, maskMove52), (EN.Certificate.SharedKeys.v25838, maskMove13), (EN.Certificate.SharedKeys.v25884, maskMove14), (EN.Certificate.SharedKeys.v25991, maskMove39), (EN.Certificate.SharedKeys.v26037, maskMove40), (EN.Certificate.SharedKeys.v26728, maskMove15), (EN.Certificate.SharedKeys.v26794, maskMove16), (EN.Certificate.SharedKeys.v27410, maskMove59), (EN.Certificate.SharedKeys.v27428, maskMove60), (EN.Certificate.SharedKeys.v28265, maskMove25), (EN.Certificate.SharedKeys.v28296, maskMove26), (EN.Certificate.SharedKeys.v27500, maskMove45), (EN.Certificate.SharedKeys.v27736, maskMove46), (EN.Certificate.SharedKeys.v28352, maskMove27), (EN.Certificate.SharedKeys.v28418, maskMove28), (EN.Certificate.SharedKeys.v28463, maskMove55), (EN.Certificate.SharedKeys.v28518, maskMove56), (EN.Certificate.SharedKeys.v28573, maskMove29), (EN.Certificate.SharedKeys.v28639, maskMove30), (EN.Certificate.SharedKeys.v28694, maskMove47), (EN.Certificate.SharedKeys.v28760, maskMove48), (EN.Certificate.SharedKeys.v28826, maskMove31), (EN.Certificate.SharedKeys.v28904, maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex4 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (3977) 2097152, #[(⟨6, 694, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39524, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05109, maskMove0), (EN.Certificate.SharedKeys.v21799, maskMove61), (EN.Certificate.SharedKeys.v24169, maskMove62), (EN.Certificate.SharedKeys.v22178, maskMove17), (EN.Certificate.SharedKeys.v24231, maskMove18), (EN.Certificate.SharedKeys.v24510, maskMove41), (EN.Certificate.SharedKeys.v24735, maskMove42), (EN.Certificate.SharedKeys.v25773, maskMove19), (EN.Certificate.SharedKeys.v26450, maskMove20), (EN.Certificate.SharedKeys.v25969, maskMove53), (EN.Certificate.SharedKeys.v26521, maskMove54), (EN.Certificate.SharedKeys.v26085, maskMove21), (EN.Certificate.SharedKeys.v26631, maskMove22), (EN.Certificate.SharedKeys.v28083, maskMove43), (EN.Certificate.SharedKeys.v28117, maskMove44), (EN.Certificate.SharedKeys.v28175, maskMove23), (EN.Certificate.SharedKeys.v28241, maskMove24), (EN.Certificate.SharedKeys.v27410, maskMove59), (EN.Certificate.SharedKeys.v27428, maskMove60), (EN.Certificate.SharedKeys.v28265, maskMove25), (EN.Certificate.SharedKeys.v28296, maskMove26), (EN.Certificate.SharedKeys.v27500, maskMove45), (EN.Certificate.SharedKeys.v27736, maskMove46), (EN.Certificate.SharedKeys.v28352, maskMove27), (EN.Certificate.SharedKeys.v28418, maskMove28), (EN.Certificate.SharedKeys.v28463, maskMove55), (EN.Certificate.SharedKeys.v28518, maskMove56), (EN.Certificate.SharedKeys.v28573, maskMove29), (EN.Certificate.SharedKeys.v28639, maskMove30), (EN.Certificate.SharedKeys.v28694, maskMove47), (EN.Certificate.SharedKeys.v28760, maskMove48), (EN.Certificate.SharedKeys.v28826, maskMove31), (EN.Certificate.SharedKeys.v28904, maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex5 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 3), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-1309631) 67108864, #[(⟨4, 15, 0, 2, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 2, #[1, 0, 1, 0]⟩, -1), (⟨5, 31, 0, 2, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 191, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 207, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00351, maskMove63), (EN.Certificate.SharedKeys.v00910, maskMove64), (EN.Certificate.SharedKeys.v01486, maskMove65), (EN.Certificate.SharedKeys.v01567, maskMove66), (EN.Certificate.SharedKeys.v02311, maskMove67), (EN.Certificate.SharedKeys.v02437, maskMove68), (EN.Certificate.SharedKeys.v02820, maskMove69), (EN.Certificate.SharedKeys.v02949, maskMove70), (EN.Certificate.SharedKeys.v03375, maskMove71)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 3), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-4125309) 33554432, #[(⟨4, 15, 0, 2, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 2, #[0, 0, 2, 0]⟩, -1), (⟨5, 59, 1, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00335, maskMove63), (EN.Certificate.SharedKeys.v01193, maskMove72), (EN.Certificate.SharedKeys.v01567, maskMove66), (EN.Certificate.SharedKeys.v02071, maskMove73), (EN.Certificate.SharedKeys.v02311, maskMove67), (EN.Certificate.SharedKeys.v02651, maskMove74), (EN.Certificate.SharedKeys.v02949, maskMove70), (EN.Certificate.SharedKeys.v03129, maskMove75), (EN.Certificate.SharedKeys.v03375, maskMove71)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 3), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-778217) 33554432, #[(⟨4, 15, 0, 2, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 2, #[0, 1, 1, 0]⟩, -1), (⟨5, 59, 0, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 63, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 0, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 0, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00341, maskMove63), (EN.Certificate.SharedKeys.v01147, maskMove76), (EN.Certificate.SharedKeys.v01486, maskMove65), (EN.Certificate.SharedKeys.v02071, maskMove73), (EN.Certificate.SharedKeys.v02311, maskMove67), (EN.Certificate.SharedKeys.v02566, maskMove77), (EN.Certificate.SharedKeys.v02820, maskMove69), (EN.Certificate.SharedKeys.v03129, maskMove75), (EN.Certificate.SharedKeys.v03375, maskMove71)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 3), #[0, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-150943) 4194304, #[(⟨4, 15, 0, 2, #[0, 0, 1, 0]⟩, 1), (⟨4, 15, 0, 2, #[0, 0, 1, 1]⟩, -1), (⟨5, 185, 0, 4, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 207, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00333, maskMove63), (EN.Certificate.SharedKeys.v01867, maskMove78), (EN.Certificate.SharedKeys.v02437, maskMove68), (EN.Certificate.SharedKeys.v02566, maskMove77), (EN.Certificate.SharedKeys.v02820, maskMove69), (EN.Certificate.SharedKeys.v02651, maskMove74), (EN.Certificate.SharedKeys.v02949, maskMove70), (EN.Certificate.SharedKeys.v03129, maskMove75), (EN.Certificate.SharedKeys.v03375, maskMove71)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-451621) 67108864, #[(⟨5, 59, 1, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 59, 1, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 123, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 759, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 761, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1915, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01200, maskMove79), (EN.Certificate.SharedKeys.v04007, maskMove80), (EN.Certificate.SharedKeys.v04287, maskMove81), (EN.Certificate.SharedKeys.v05278, maskMove82), (EN.Certificate.SharedKeys.v05920, maskMove83), (EN.Certificate.SharedKeys.v05592, maskMove84), (EN.Certificate.SharedKeys.v06518, maskMove85), (EN.Certificate.SharedKeys.v08400, maskMove86), (EN.Certificate.SharedKeys.v08978, maskMove87), (EN.Certificate.SharedKeys.v06176, maskMove88), (EN.Certificate.SharedKeys.v06621, maskMove89), (EN.Certificate.SharedKeys.v08846, maskMove90), (EN.Certificate.SharedKeys.v09056, maskMove91), (EN.Certificate.SharedKeys.v09675, maskMove92), (EN.Certificate.SharedKeys.v10256, maskMove93), (EN.Certificate.SharedKeys.v10665, maskMove94), (EN.Certificate.SharedKeys.v10900, maskMove95)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-3074907) 67108864, #[(⟨5, 59, 1, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 59, 1, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 694, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 761, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1749, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1915, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01188, maskMove79), (EN.Certificate.SharedKeys.v05120, maskMove96), (EN.Certificate.SharedKeys.v05592, maskMove84), (EN.Certificate.SharedKeys.v06115, maskMove97), (EN.Certificate.SharedKeys.v06518, maskMove85), (EN.Certificate.SharedKeys.v08243, maskMove98), (EN.Certificate.SharedKeys.v08400, maskMove86), (EN.Certificate.SharedKeys.v08721, maskMove99), (EN.Certificate.SharedKeys.v08978, maskMove87), (EN.Certificate.SharedKeys.v09544, maskMove100), (EN.Certificate.SharedKeys.v09675, maskMove92), (EN.Certificate.SharedKeys.v09715, maskMove101), (EN.Certificate.SharedKeys.v10256, maskMove93), (EN.Certificate.SharedKeys.v10382, maskMove102), (EN.Certificate.SharedKeys.v10665, maskMove94), (EN.Certificate.SharedKeys.v10713, maskMove103), (EN.Certificate.SharedKeys.v10900, maskMove95)]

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
  replayPatternAt 3 ⟨59, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-3491057) 67108864, #[(⟨5, 59, 1, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 59, 1, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 123, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 247, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 761, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 759, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1915, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01195, maskMove79), (EN.Certificate.SharedKeys.v04057, maskMove104), (EN.Certificate.SharedKeys.v04287, maskMove81), (EN.Certificate.SharedKeys.v05375, maskMove105), (EN.Certificate.SharedKeys.v05920, maskMove83), (EN.Certificate.SharedKeys.v06115, maskMove97), (EN.Certificate.SharedKeys.v06518, maskMove85), (EN.Certificate.SharedKeys.v08721, maskMove99), (EN.Certificate.SharedKeys.v08978, maskMove87), (EN.Certificate.SharedKeys.v05652, maskMove106), (EN.Certificate.SharedKeys.v06621, maskMove89), (EN.Certificate.SharedKeys.v08446, maskMove107), (EN.Certificate.SharedKeys.v09056, maskMove91), (EN.Certificate.SharedKeys.v09715, maskMove101), (EN.Certificate.SharedKeys.v10256, maskMove93), (EN.Certificate.SharedKeys.v10713, maskMove103), (EN.Certificate.SharedKeys.v10900, maskMove95)]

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
  replayPatternAt 3 ⟨59, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (1062451) 33554432, #[(⟨5, 59, 1, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 59, 1, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 691, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 759, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01191, maskMove79), (EN.Certificate.SharedKeys.v04917, maskMove108), (EN.Certificate.SharedKeys.v05278, maskMove82), (EN.Certificate.SharedKeys.v05375, maskMove105), (EN.Certificate.SharedKeys.v05920, maskMove83), (EN.Certificate.SharedKeys.v08243, maskMove98), (EN.Certificate.SharedKeys.v08400, maskMove86), (EN.Certificate.SharedKeys.v08721, maskMove99), (EN.Certificate.SharedKeys.v08978, maskMove87), (EN.Certificate.SharedKeys.v08302, maskMove109), (EN.Certificate.SharedKeys.v08846, maskMove90), (EN.Certificate.SharedKeys.v08446, maskMove107), (EN.Certificate.SharedKeys.v09056, maskMove91), (EN.Certificate.SharedKeys.v10382, maskMove102), (EN.Certificate.SharedKeys.v10665, maskMove94), (EN.Certificate.SharedKeys.v10713, maskMove103), (EN.Certificate.SharedKeys.v10900, maskMove95)]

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
  replayPatternAt 3 ⟨59, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (1627965) 67108864, #[(⟨5, 59, 1, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 59, 1, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 694, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 761, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1915, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1749, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 6, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01187, maskMove79), (EN.Certificate.SharedKeys.v05186, maskMove110), (EN.Certificate.SharedKeys.v06176, maskMove88), (EN.Certificate.SharedKeys.v05652, maskMove106), (EN.Certificate.SharedKeys.v06621, maskMove89), (EN.Certificate.SharedKeys.v08302, maskMove109), (EN.Certificate.SharedKeys.v08846, maskMove90), (EN.Certificate.SharedKeys.v08446, maskMove107), (EN.Certificate.SharedKeys.v09056, maskMove91), (EN.Certificate.SharedKeys.v09544, maskMove100), (EN.Certificate.SharedKeys.v09675, maskMove92), (EN.Certificate.SharedKeys.v09715, maskMove101), (EN.Certificate.SharedKeys.v10256, maskMove93), (EN.Certificate.SharedKeys.v10382, maskMove102), (EN.Certificate.SharedKeys.v10665, maskMove94), (EN.Certificate.SharedKeys.v10713, maskMove103), (EN.Certificate.SharedKeys.v10900, maskMove95)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-2379259) 33554432, #[(⟨6, 694, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2422, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2937, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05121, maskMove0), (EN.Certificate.SharedKeys.v16289, maskMove111), (EN.Certificate.SharedKeys.v16943, maskMove2), (EN.Certificate.SharedKeys.v17040, maskMove34), (EN.Certificate.SharedKeys.v18530, maskMove4), (EN.Certificate.SharedKeys.v18122, maskMove50), (EN.Certificate.SharedKeys.v18861, maskMove6), (EN.Certificate.SharedKeys.v21967, maskMove36), (EN.Certificate.SharedKeys.v22589, maskMove8), (EN.Certificate.SharedKeys.v18232, maskMove58), (EN.Certificate.SharedKeys.v22199, maskMove10), (EN.Certificate.SharedKeys.v19071, maskMove38), (EN.Certificate.SharedKeys.v22774, maskMove12), (EN.Certificate.SharedKeys.v25678, maskMove52), (EN.Certificate.SharedKeys.v25885, maskMove14), (EN.Certificate.SharedKeys.v26038, maskMove40), (EN.Certificate.SharedKeys.v26795, maskMove16), (EN.Certificate.SharedKeys.v24166, maskMove62), (EN.Certificate.SharedKeys.v24232, maskMove112), (EN.Certificate.SharedKeys.v24729, maskMove42), (EN.Certificate.SharedKeys.v26451, maskMove113), (EN.Certificate.SharedKeys.v26523, maskMove54), (EN.Certificate.SharedKeys.v26633, maskMove22), (EN.Certificate.SharedKeys.v28118, maskMove44), (EN.Certificate.SharedKeys.v28242, maskMove24), (EN.Certificate.SharedKeys.v27429, maskMove114), (EN.Certificate.SharedKeys.v28297, maskMove26), (EN.Certificate.SharedKeys.v27737, maskMove115), (EN.Certificate.SharedKeys.v28419, maskMove28), (EN.Certificate.SharedKeys.v28519, maskMove56), (EN.Certificate.SharedKeys.v28640, maskMove30), (EN.Certificate.SharedKeys.v28761, maskMove48), (EN.Certificate.SharedKeys.v28905, maskMove32)]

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
  replayPatternAt 4 ⟨694, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-3828347) 67108864, #[(⟨6, 694, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2546, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6890, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05120, maskMove0), (EN.Certificate.SharedKeys.v16432, maskMove1), (EN.Certificate.SharedKeys.v16943, maskMove2), (EN.Certificate.SharedKeys.v18395, maskMove3), (EN.Certificate.SharedKeys.v18530, maskMove4), (EN.Certificate.SharedKeys.v18454, maskMove5), (EN.Certificate.SharedKeys.v18861, maskMove6), (EN.Certificate.SharedKeys.v22532, maskMove7), (EN.Certificate.SharedKeys.v22589, maskMove8), (EN.Certificate.SharedKeys.v22058, maskMove9), (EN.Certificate.SharedKeys.v22199, maskMove10), (EN.Certificate.SharedKeys.v22686, maskMove11), (EN.Certificate.SharedKeys.v22774, maskMove12), (EN.Certificate.SharedKeys.v25840, maskMove13), (EN.Certificate.SharedKeys.v25885, maskMove14), (EN.Certificate.SharedKeys.v26729, maskMove15), (EN.Certificate.SharedKeys.v26795, maskMove16), (EN.Certificate.SharedKeys.v22169, maskMove17), (EN.Certificate.SharedKeys.v24232, maskMove112), (EN.Certificate.SharedKeys.v25769, maskMove19), (EN.Certificate.SharedKeys.v26451, maskMove113), (EN.Certificate.SharedKeys.v26086, maskMove21), (EN.Certificate.SharedKeys.v26633, maskMove22), (EN.Certificate.SharedKeys.v28176, maskMove23), (EN.Certificate.SharedKeys.v28242, maskMove24), (EN.Certificate.SharedKeys.v28266, maskMove25), (EN.Certificate.SharedKeys.v28297, maskMove26), (EN.Certificate.SharedKeys.v28353, maskMove27), (EN.Certificate.SharedKeys.v28419, maskMove28), (EN.Certificate.SharedKeys.v28574, maskMove29), (EN.Certificate.SharedKeys.v28640, maskMove30), (EN.Certificate.SharedKeys.v28827, maskMove31), (EN.Certificate.SharedKeys.v28905, maskMove32)]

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

end EN.Certificate.ReplayDegreeRows.Rows05008
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05024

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
  witness := ⟨#[0, 4, 3, 2, 1, 6, 5], #[0, 4, 3, 2, 1, 6, 5]⟩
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
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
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
  witness := ⟨#[0, 4, 1, 6, 3, 5, 2], #[0, 2, 6, 4, 1, 5, 3]⟩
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
  witness := ⟨#[3, 1, 2, 4, 5, 0, 6], #[5, 1, 2, 0, 3, 4, 6]⟩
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
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 3
  source := 279
  destination := 59
  witness := ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 3
  source := 287
  destination := 63
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 3
  source := 343
  destination := 187
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 3
  source := 351
  destination := 191
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 3
  source := 791
  destination := 221
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 3
  source := 799
  destination := 223
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 3
  source := 855
  destination := 254
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 3
  source := 863
  destination := 255
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 3
  source := 535
  destination := 185
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 3
  source := 543
  destination := 207
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 3
  source := 599
  destination := 221
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 3
  source := 607
  destination := 223
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 3
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 3
  source := 95
  destination := 63
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 3
  source := 87
  destination := 59
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 3
  source := 185
  destination := 185
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 8809
  destination := 694
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 8825
  destination := 762
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 9065
  destination := 923
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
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
  source := 10857
  destination := 1780
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 10873
  destination := 1788
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 11113
  destination := 5873
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 11129
  destination := 5875
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 25193
  destination := 1881
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 25209
  destination := 5941
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 25449
  destination := 1885
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 25465
  destination := 5943
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 27241
  destination := 5948
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 27257
  destination := 5949
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 27497
  destination := 5950
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 27513
  destination := 5951
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 633
  destination := 633
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 889
  destination := 761
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 2681
  destination := 762
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 2937
  destination := 1781
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 17017
  destination := 5907
  witness := ⟨#[2, 0, 1, 5, 3, 4], #[1, 2, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 4
  source := 17273
  destination := 5911
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 4
  source := 19065
  destination := 5941
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 4
  source := 19321
  destination := 5943
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 4
  source := 873
  destination := 663
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 4
  source := 2921
  destination := 923
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 4
  source := 17257
  destination := 926
  witness := ⟨#[4, 0, 2, 3, 1, 5], #[1, 4, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 4
  source := 19305
  destination := 1885
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 4
  source := 2665
  destination := 694
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 4
  source := 19049
  destination := 1881
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 4
  source := 17001
  destination := 760
  witness := ⟨#[4, 1, 2, 3, 0, 5], #[4, 1, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 3
  source := 59
  destination := 59
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 4
  source := 123
  destination := 123
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 4
  source := 379
  destination := 247
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 4
  source := 2171
  destination := 695
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 4
  source := 2427
  destination := 759
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 4
  source := 8315
  destination := 701
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove115 : CheckedMaskMove where
  level := 4
  source := 8571
  destination := 763
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove116 : CheckedMaskMove where
  level := 4
  source := 10363
  destination := 1751
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove117 : CheckedMaskMove where
  level := 4
  source := 10619
  destination := 1783
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove118 : CheckedMaskMove where
  level := 4
  source := 16507
  destination := 761
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove119 : CheckedMaskMove where
  level := 4
  source := 16763
  destination := 763
  witness := ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove120 : CheckedMaskMove where
  level := 4
  source := 18555
  destination := 1781
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove121 : CheckedMaskMove where
  level := 4
  source := 18811
  destination := 1783
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove122 : CheckedMaskMove where
  level := 4
  source := 24699
  destination := 1883
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove123 : CheckedMaskMove where
  level := 4
  source := 24955
  destination := 1915
  witness := ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove124 : CheckedMaskMove where
  level := 4
  source := 26747
  destination := 1917
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove125 : CheckedMaskMove where
  level := 4
  source := 27003
  destination := 1919
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove126 : CheckedMaskMove where
  level := 4
  source := 8299
  destination := 694
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove127 : CheckedMaskMove where
  level := 4
  source := 8555
  destination := 761
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove128 : CheckedMaskMove where
  level := 4
  source := 10347
  destination := 1749
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove129 : CheckedMaskMove where
  level := 4
  source := 10603
  destination := 1781
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove130 : CheckedMaskMove where
  level := 4
  source := 24683
  destination := 1881
  witness := ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove131 : CheckedMaskMove where
  level := 4
  source := 24939
  destination := 1883
  witness := ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove132 : CheckedMaskMove where
  level := 4
  source := 26731
  destination := 1916
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove133 : CheckedMaskMove where
  level := 4
  source := 26987
  destination := 1917
  witness := ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove134 : CheckedMaskMove where
  level := 4
  source := 363
  destination := 123
  witness := ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove135 : CheckedMaskMove where
  level := 4
  source := 2411
  destination := 695
  witness := ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove136 : CheckedMaskMove where
  level := 4
  source := 16747
  destination := 701
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove137 : CheckedMaskMove where
  level := 4
  source := 18795
  destination := 1751
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-359245) 33554432, #[(⟨6, 694, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2859, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2937, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6890, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05119, maskMove0), (EN.Certificate.SharedKeys.v16717, maskMove1), (EN.Certificate.SharedKeys.v17040, maskMove2), (EN.Certificate.SharedKeys.v18395, maskMove3), (EN.Certificate.SharedKeys.v18530, maskMove4), (EN.Certificate.SharedKeys.v21831, maskMove5), (EN.Certificate.SharedKeys.v21967, maskMove6), (EN.Certificate.SharedKeys.v22532, maskMove7), (EN.Certificate.SharedKeys.v22589, maskMove8), (EN.Certificate.SharedKeys.v18945, maskMove9), (EN.Certificate.SharedKeys.v19071, maskMove10), (EN.Certificate.SharedKeys.v22686, maskMove11), (EN.Certificate.SharedKeys.v22774, maskMove12), (EN.Certificate.SharedKeys.v25992, maskMove13), (EN.Certificate.SharedKeys.v26038, maskMove14), (EN.Certificate.SharedKeys.v26729, maskMove15), (EN.Certificate.SharedKeys.v26795, maskMove16), (EN.Certificate.SharedKeys.v24507, maskMove17), (EN.Certificate.SharedKeys.v24729, maskMove18), (EN.Certificate.SharedKeys.v25769, maskMove19), (EN.Certificate.SharedKeys.v26451, maskMove20), (EN.Certificate.SharedKeys.v28084, maskMove21), (EN.Certificate.SharedKeys.v28118, maskMove22), (EN.Certificate.SharedKeys.v28176, maskMove23), (EN.Certificate.SharedKeys.v28242, maskMove24), (EN.Certificate.SharedKeys.v27496, maskMove25), (EN.Certificate.SharedKeys.v27737, maskMove26), (EN.Certificate.SharedKeys.v28353, maskMove27), (EN.Certificate.SharedKeys.v28419, maskMove28), (EN.Certificate.SharedKeys.v28695, maskMove29), (EN.Certificate.SharedKeys.v28761, maskMove30), (EN.Certificate.SharedKeys.v28827, maskMove31), (EN.Certificate.SharedKeys.v28905, maskMove32)]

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
  replayPatternAt 4 ⟨694, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (82885) 4194304, #[(⟨6, 694, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6821, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05118, maskMove0), (EN.Certificate.SharedKeys.v17926, maskMove33), (EN.Certificate.SharedKeys.v18122, maskMove34), (EN.Certificate.SharedKeys.v18454, maskMove35), (EN.Certificate.SharedKeys.v18861, maskMove36), (EN.Certificate.SharedKeys.v21831, maskMove5), (EN.Certificate.SharedKeys.v21967, maskMove6), (EN.Certificate.SharedKeys.v22532, maskMove7), (EN.Certificate.SharedKeys.v22589, maskMove8), (EN.Certificate.SharedKeys.v25622, maskMove37), (EN.Certificate.SharedKeys.v25678, maskMove38), (EN.Certificate.SharedKeys.v25840, maskMove39), (EN.Certificate.SharedKeys.v25885, maskMove40), (EN.Certificate.SharedKeys.v25992, maskMove13), (EN.Certificate.SharedKeys.v26038, maskMove14), (EN.Certificate.SharedKeys.v26729, maskMove15), (EN.Certificate.SharedKeys.v26795, maskMove16), (EN.Certificate.SharedKeys.v25970, maskMove41), (EN.Certificate.SharedKeys.v26523, maskMove42), (EN.Certificate.SharedKeys.v26086, maskMove43), (EN.Certificate.SharedKeys.v26633, maskMove44), (EN.Certificate.SharedKeys.v28084, maskMove21), (EN.Certificate.SharedKeys.v28118, maskMove22), (EN.Certificate.SharedKeys.v28176, maskMove23), (EN.Certificate.SharedKeys.v28242, maskMove24), (EN.Certificate.SharedKeys.v28464, maskMove45), (EN.Certificate.SharedKeys.v28519, maskMove46), (EN.Certificate.SharedKeys.v28574, maskMove47), (EN.Certificate.SharedKeys.v28640, maskMove48), (EN.Certificate.SharedKeys.v28695, maskMove29), (EN.Certificate.SharedKeys.v28761, maskMove30), (EN.Certificate.SharedKeys.v28827, maskMove31), (EN.Certificate.SharedKeys.v28905, maskMove32)]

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
  replayPatternAt 4 ⟨694, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-3244191) 67108864, #[(⟨6, 694, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6826, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05117, maskMove0), (EN.Certificate.SharedKeys.v17999, maskMove49), (EN.Certificate.SharedKeys.v18232, maskMove50), (EN.Certificate.SharedKeys.v22058, maskMove51), (EN.Certificate.SharedKeys.v22199, maskMove52), (EN.Certificate.SharedKeys.v18945, maskMove9), (EN.Certificate.SharedKeys.v19071, maskMove10), (EN.Certificate.SharedKeys.v22686, maskMove11), (EN.Certificate.SharedKeys.v22774, maskMove12), (EN.Certificate.SharedKeys.v25622, maskMove37), (EN.Certificate.SharedKeys.v25678, maskMove38), (EN.Certificate.SharedKeys.v25840, maskMove39), (EN.Certificate.SharedKeys.v25885, maskMove40), (EN.Certificate.SharedKeys.v25992, maskMove13), (EN.Certificate.SharedKeys.v26038, maskMove14), (EN.Certificate.SharedKeys.v26729, maskMove15), (EN.Certificate.SharedKeys.v26795, maskMove16), (EN.Certificate.SharedKeys.v27404, maskMove53), (EN.Certificate.SharedKeys.v27429, maskMove54), (EN.Certificate.SharedKeys.v28266, maskMove55), (EN.Certificate.SharedKeys.v28297, maskMove56), (EN.Certificate.SharedKeys.v27496, maskMove25), (EN.Certificate.SharedKeys.v27737, maskMove26), (EN.Certificate.SharedKeys.v28353, maskMove27), (EN.Certificate.SharedKeys.v28419, maskMove28), (EN.Certificate.SharedKeys.v28464, maskMove45), (EN.Certificate.SharedKeys.v28519, maskMove46), (EN.Certificate.SharedKeys.v28574, maskMove47), (EN.Certificate.SharedKeys.v28640, maskMove48), (EN.Certificate.SharedKeys.v28695, maskMove29), (EN.Certificate.SharedKeys.v28761, maskMove30), (EN.Certificate.SharedKeys.v28827, maskMove31), (EN.Certificate.SharedKeys.v28905, maskMove32)]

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
  replayPatternAt 4 ⟨694, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-3436777) 67108864, #[(⟨6, 694, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39524, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05116, maskMove0), (EN.Certificate.SharedKeys.v21791, maskMove57), (EN.Certificate.SharedKeys.v24166, maskMove58), (EN.Certificate.SharedKeys.v22169, maskMove59), (EN.Certificate.SharedKeys.v24232, maskMove60), (EN.Certificate.SharedKeys.v24507, maskMove17), (EN.Certificate.SharedKeys.v24729, maskMove18), (EN.Certificate.SharedKeys.v25769, maskMove19), (EN.Certificate.SharedKeys.v26451, maskMove20), (EN.Certificate.SharedKeys.v25970, maskMove41), (EN.Certificate.SharedKeys.v26523, maskMove42), (EN.Certificate.SharedKeys.v26086, maskMove43), (EN.Certificate.SharedKeys.v26633, maskMove44), (EN.Certificate.SharedKeys.v28084, maskMove21), (EN.Certificate.SharedKeys.v28118, maskMove22), (EN.Certificate.SharedKeys.v28176, maskMove23), (EN.Certificate.SharedKeys.v28242, maskMove24), (EN.Certificate.SharedKeys.v27404, maskMove53), (EN.Certificate.SharedKeys.v27429, maskMove54), (EN.Certificate.SharedKeys.v28266, maskMove55), (EN.Certificate.SharedKeys.v28297, maskMove56), (EN.Certificate.SharedKeys.v27496, maskMove25), (EN.Certificate.SharedKeys.v27737, maskMove26), (EN.Certificate.SharedKeys.v28353, maskMove27), (EN.Certificate.SharedKeys.v28419, maskMove28), (EN.Certificate.SharedKeys.v28464, maskMove45), (EN.Certificate.SharedKeys.v28519, maskMove46), (EN.Certificate.SharedKeys.v28574, maskMove47), (EN.Certificate.SharedKeys.v28640, maskMove48), (EN.Certificate.SharedKeys.v28695, maskMove29), (EN.Certificate.SharedKeys.v28761, maskMove30), (EN.Certificate.SharedKeys.v28827, maskMove31), (EN.Certificate.SharedKeys.v28905, maskMove32)]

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
  replayPatternAt 2 ⟨15, (0, 3), (1, 2), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-535595) 16777216, #[(⟨4, 15, 2, 3, #[0, 0, 1, 1]⟩, 1), (⟨4, 15, 2, 3, #[0, 0, 2, 1]⟩, -1), (⟨5, 59, 1, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 6, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 63, 3, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 6, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 187, 3, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 254, 3, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 191, 3, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 255, 3, 7, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00430, maskMove61), (EN.Certificate.SharedKeys.v01234, maskMove62), (EN.Certificate.SharedKeys.v01647, maskMove63), (EN.Certificate.SharedKeys.v02172, maskMove64), (EN.Certificate.SharedKeys.v02379, maskMove65), (EN.Certificate.SharedKeys.v02687, maskMove66), (EN.Certificate.SharedKeys.v02991, maskMove67), (EN.Certificate.SharedKeys.v03250, maskMove68), (EN.Certificate.SharedKeys.v03496, maskMove69)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 3), (1, 2), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-3449715) 67108864, #[(⟨4, 15, 2, 3, #[0, 0, 1, 1]⟩, 1), (⟨4, 15, 2, 3, #[0, 0, 1, 2]⟩, -1), (⟨5, 185, 0, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 6, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 207, 0, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 223, 2, 6, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 6, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 254, 3, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 2, 6, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 255, 3, 7, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00428, maskMove61), (EN.Certificate.SharedKeys.v01898, maskMove70), (EN.Certificate.SharedKeys.v02486, maskMove71), (EN.Certificate.SharedKeys.v02679, maskMove72), (EN.Certificate.SharedKeys.v02983, maskMove73), (EN.Certificate.SharedKeys.v02687, maskMove66), (EN.Certificate.SharedKeys.v02991, maskMove67), (EN.Certificate.SharedKeys.v03250, maskMove68), (EN.Certificate.SharedKeys.v03496, maskMove69)]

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
  replayPatternAt 2 ⟨15, (0, 3), (1, 2), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-767555) 16777216, #[(⟨4, 15, 2, 3, #[0, 0, 1, 1]⟩, 1), (⟨4, 15, 2, 3, #[1, 0, 1, 1]⟩, -1), (⟨5, 31, 2, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 63, 3, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 207, 0, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 223, 2, 6, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 63, 3, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 191, 3, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 223, 2, 6, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 255, 3, 7, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00439, maskMove61), (EN.Certificate.SharedKeys.v00977, maskMove74), (EN.Certificate.SharedKeys.v01643, maskMove75), (EN.Certificate.SharedKeys.v01647, maskMove63), (EN.Certificate.SharedKeys.v02379, maskMove65), (EN.Certificate.SharedKeys.v02486, maskMove71), (EN.Certificate.SharedKeys.v02983, maskMove73), (EN.Certificate.SharedKeys.v02991, maskMove67), (EN.Certificate.SharedKeys.v03496, maskMove69)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 3), (1, 2), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-2589563) 67108864, #[(⟨4, 15, 2, 3, #[0, 0, 1, 1]⟩, 1), (⟨4, 15, 2, 3, #[0, 1, 1, 1]⟩, -1), (⟨5, 59, 1, 5, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 187, 3, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 221, 2, 6, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 254, 3, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 63, 3, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 191, 3, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 223, 2, 6, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 255, 3, 7, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00433, maskMove61), (EN.Certificate.SharedKeys.v01225, maskMove76), (EN.Certificate.SharedKeys.v01643, maskMove75), (EN.Certificate.SharedKeys.v02172, maskMove64), (EN.Certificate.SharedKeys.v02379, maskMove65), (EN.Certificate.SharedKeys.v02679, maskMove72), (EN.Certificate.SharedKeys.v02983, maskMove73), (EN.Certificate.SharedKeys.v03250, maskMove68), (EN.Certificate.SharedKeys.v03496, maskMove69)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-366529) 16777216, #[(⟨5, 185, 0, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 185, 0, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 694, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5873, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 5, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5950, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 5, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01890, maskMove77), (EN.Certificate.SharedKeys.v05128, maskMove78), (EN.Certificate.SharedKeys.v06240, maskMove79), (EN.Certificate.SharedKeys.v07147, maskMove80), (EN.Certificate.SharedKeys.v08709, maskMove81), (EN.Certificate.SharedKeys.v08554, maskMove82), (EN.Certificate.SharedKeys.v09109, maskMove83), (EN.Certificate.SharedKeys.v11962, maskMove84), (EN.Certificate.SharedKeys.v12058, maskMove85), (EN.Certificate.SharedKeys.v09558, maskMove86), (EN.Certificate.SharedKeys.v12564, maskMove87), (EN.Certificate.SharedKeys.v09930, maskMove88), (EN.Certificate.SharedKeys.v12694, maskMove89), (EN.Certificate.SharedKeys.v12814, maskMove90), (EN.Certificate.SharedKeys.v12981, maskMove91), (EN.Certificate.SharedKeys.v13123, maskMove92), (EN.Certificate.SharedKeys.v13340, maskMove93)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (171481) 16777216, #[(⟨5, 185, 0, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 185, 0, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 633, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1788, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5907, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5941, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 5, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 5, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01898, maskMove77), (EN.Certificate.SharedKeys.v04511, maskMove94), (EN.Certificate.SharedKeys.v06103, maskMove95), (EN.Certificate.SharedKeys.v06238, maskMove96), (EN.Certificate.SharedKeys.v08707, maskMove97), (EN.Certificate.SharedKeys.v06240, maskMove79), (EN.Certificate.SharedKeys.v08709, maskMove81), (EN.Certificate.SharedKeys.v09109, maskMove83), (EN.Certificate.SharedKeys.v12058, maskMove85), (EN.Certificate.SharedKeys.v12323, maskMove98), (EN.Certificate.SharedKeys.v12384, maskMove99), (EN.Certificate.SharedKeys.v12560, maskMove100), (EN.Certificate.SharedKeys.v12690, maskMove101), (EN.Certificate.SharedKeys.v12564, maskMove87), (EN.Certificate.SharedKeys.v12694, maskMove89), (EN.Certificate.SharedKeys.v12981, maskMove91), (EN.Certificate.SharedKeys.v13340, maskMove93)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (265161) 16777216, #[(⟨5, 185, 0, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 185, 0, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 663, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 923, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5873, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 926, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 5, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01894, maskMove77), (EN.Certificate.SharedKeys.v04779, maskMove102), (EN.Certificate.SharedKeys.v06103, maskMove95), (EN.Certificate.SharedKeys.v07144, maskMove103), (EN.Certificate.SharedKeys.v08707, maskMove97), (EN.Certificate.SharedKeys.v07147, maskMove80), (EN.Certificate.SharedKeys.v08709, maskMove81), (EN.Certificate.SharedKeys.v11962, maskMove84), (EN.Certificate.SharedKeys.v12058, maskMove85), (EN.Certificate.SharedKeys.v07272, maskMove104), (EN.Certificate.SharedKeys.v12384, maskMove99), (EN.Certificate.SharedKeys.v09926, maskMove105), (EN.Certificate.SharedKeys.v12690, maskMove101), (EN.Certificate.SharedKeys.v09930, maskMove88), (EN.Certificate.SharedKeys.v12694, maskMove89), (EN.Certificate.SharedKeys.v13123, maskMove92), (EN.Certificate.SharedKeys.v13340, maskMove93)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-1655167) 33554432, #[(⟨5, 185, 0, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 185, 0, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 694, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1780, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1788, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5873, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 5, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 5, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01891, maskMove77), (EN.Certificate.SharedKeys.v05125, maskMove106), (EN.Certificate.SharedKeys.v06238, maskMove96), (EN.Certificate.SharedKeys.v07144, maskMove103), (EN.Certificate.SharedKeys.v08707, maskMove97), (EN.Certificate.SharedKeys.v08554, maskMove82), (EN.Certificate.SharedKeys.v09109, maskMove83), (EN.Certificate.SharedKeys.v11962, maskMove84), (EN.Certificate.SharedKeys.v12058, maskMove85), (EN.Certificate.SharedKeys.v09554, maskMove107), (EN.Certificate.SharedKeys.v12560, maskMove100), (EN.Certificate.SharedKeys.v09926, maskMove105), (EN.Certificate.SharedKeys.v12690, maskMove101), (EN.Certificate.SharedKeys.v12814, maskMove90), (EN.Certificate.SharedKeys.v12981, maskMove91), (EN.Certificate.SharedKeys.v13123, maskMove92), (EN.Certificate.SharedKeys.v13340, maskMove93)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-83137) 16777216, #[(⟨5, 185, 0, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 185, 0, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 760, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5941, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 5, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 5, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01889, maskMove77), (EN.Certificate.SharedKeys.v06060, maskMove108), (EN.Certificate.SharedKeys.v12323, maskMove98), (EN.Certificate.SharedKeys.v07272, maskMove104), (EN.Certificate.SharedKeys.v12384, maskMove99), (EN.Certificate.SharedKeys.v09554, maskMove107), (EN.Certificate.SharedKeys.v12560, maskMove100), (EN.Certificate.SharedKeys.v09926, maskMove105), (EN.Certificate.SharedKeys.v12690, maskMove101), (EN.Certificate.SharedKeys.v09558, maskMove86), (EN.Certificate.SharedKeys.v12564, maskMove87), (EN.Certificate.SharedKeys.v09930, maskMove88), (EN.Certificate.SharedKeys.v12694, maskMove89), (EN.Certificate.SharedKeys.v12814, maskMove90), (EN.Certificate.SharedKeys.v12981, maskMove91), (EN.Certificate.SharedKeys.v13123, maskMove92), (EN.Certificate.SharedKeys.v13340, maskMove93)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-2383095) 67108864, #[(⟨5, 59, 1, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 59, 1, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 123, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 3, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 759, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 761, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1915, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01234, maskMove109), (EN.Certificate.SharedKeys.v04019, maskMove110), (EN.Certificate.SharedKeys.v04303, maskMove111), (EN.Certificate.SharedKeys.v05292, maskMove112), (EN.Certificate.SharedKeys.v05936, maskMove113), (EN.Certificate.SharedKeys.v05599, maskMove114), (EN.Certificate.SharedKeys.v06532, maskMove115), (EN.Certificate.SharedKeys.v08413, maskMove116), (EN.Certificate.SharedKeys.v08997, maskMove117), (EN.Certificate.SharedKeys.v06151, maskMove118), (EN.Certificate.SharedKeys.v06572, maskMove119), (EN.Certificate.SharedKeys.v08776, maskMove120), (EN.Certificate.SharedKeys.v09015, maskMove121), (EN.Certificate.SharedKeys.v09695, maskMove122), (EN.Certificate.SharedKeys.v10266, maskMove123), (EN.Certificate.SharedKeys.v10679, maskMove124), (EN.Certificate.SharedKeys.v10912, maskMove125)]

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
  replayPatternAt 3 ⟨59, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-2287775) 67108864, #[(⟨5, 59, 1, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 59, 1, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 694, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 761, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1749, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1883, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1915, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 8, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01222, maskMove109), (EN.Certificate.SharedKeys.v05127, maskMove126), (EN.Certificate.SharedKeys.v05599, maskMove114), (EN.Certificate.SharedKeys.v06122, maskMove127), (EN.Certificate.SharedKeys.v06532, maskMove115), (EN.Certificate.SharedKeys.v08264, maskMove128), (EN.Certificate.SharedKeys.v08413, maskMove116), (EN.Certificate.SharedKeys.v08742, maskMove129), (EN.Certificate.SharedKeys.v08997, maskMove117), (EN.Certificate.SharedKeys.v09555, maskMove130), (EN.Certificate.SharedKeys.v09695, maskMove122), (EN.Certificate.SharedKeys.v09687, maskMove131), (EN.Certificate.SharedKeys.v10266, maskMove123), (EN.Certificate.SharedKeys.v10394, maskMove132), (EN.Certificate.SharedKeys.v10679, maskMove124), (EN.Certificate.SharedKeys.v10692, maskMove133), (EN.Certificate.SharedKeys.v10912, maskMove125)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-537737) 67108864, #[(⟨5, 59, 1, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 59, 1, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 123, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 247, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 761, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 759, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1915, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 8, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01229, maskMove109), (EN.Certificate.SharedKeys.v04038, maskMove134), (EN.Certificate.SharedKeys.v04303, maskMove111), (EN.Certificate.SharedKeys.v05347, maskMove135), (EN.Certificate.SharedKeys.v05936, maskMove113), (EN.Certificate.SharedKeys.v06122, maskMove127), (EN.Certificate.SharedKeys.v06532, maskMove115), (EN.Certificate.SharedKeys.v08742, maskMove129), (EN.Certificate.SharedKeys.v08997, maskMove117), (EN.Certificate.SharedKeys.v05631, maskMove136), (EN.Certificate.SharedKeys.v06572, maskMove119), (EN.Certificate.SharedKeys.v08425, maskMove137), (EN.Certificate.SharedKeys.v09015, maskMove121), (EN.Certificate.SharedKeys.v09687, maskMove131), (EN.Certificate.SharedKeys.v10266, maskMove123), (EN.Certificate.SharedKeys.v10692, maskMove133), (EN.Certificate.SharedKeys.v10912, maskMove125)]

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

end EN.Certificate.ReplayDegreeRows.Rows05024
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05040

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
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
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
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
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
  level := 4
  source := 16491
  destination := 694
  witness := ⟨#[2, 0, 3, 5, 1, 4], #[1, 4, 0, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 16507
  destination := 761
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 16747
  destination := 701
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 16763
  destination := 763
  witness := ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 24683
  destination := 1881
  witness := ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 24699
  destination := 1883
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 24939
  destination := 1883
  witness := ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 24955
  destination := 1915
  witness := ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 694
  destination := 694
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 2422
  destination := 2422
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 3446
  destination := 2926
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 18806
  destination := 2937
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 19830
  destination := 6894
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 133494
  destination := 6830
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 134518
  destination := 7086
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 149878
  destination := 39534
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 150902
  destination := 39662
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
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
  source := 527734
  destination := 39541
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 543094
  destination := 7093
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 544118
  destination := 39667
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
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
  source := 658806
  destination := 43885
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 674166
  destination := 43891
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 675190
  destination := 44013
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1050998
  destination := 41954
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1052022
  destination := 41958
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1067382
  destination := 42221
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1068406
  destination := 44006
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1182070
  destination := 44008
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1183094
  destination := 44010
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1198454
  destination := 44461
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1199478
  destination := 44463
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1575286
  destination := 44339
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1576310
  destination := 44467
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1591670
  destination := 44403
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1592694
  destination := 44471
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1706358
  destination := 44473
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1707382
  destination := 44475
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1722742
  destination := 44477
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1723766
  destination := 44479
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 3414
  destination := 2546
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 19798
  destination := 6890
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 134486
  destination := 6892
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 150870
  destination := 39658
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 527702
  destination := 39537
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 544086
  destination := 39665
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 658774
  destination := 43884
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 675158
  destination := 44012
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 1051990
  destination := 39540
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 1068374
  destination := 43878
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 1183062
  destination := 43892
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 1199446
  destination := 44462
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1576278
  destination := 44466
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1592662
  destination := 44470
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1707350
  destination := 44474
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1723734
  destination := 44478
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 18774
  destination := 2859
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 149846
  destination := 39526
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 543062
  destination := 7089
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 674134
  destination := 43889
  witness := ⟨#[0, 4, 1, 5, 3, 6, 2], #[0, 2, 6, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1067350
  destination := 42101
  witness := ⟨#[1, 3, 0, 6, 4, 2, 5], #[2, 0, 5, 1, 4, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1198422
  destination := 44460
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1591638
  destination := 44341
  witness := ⟨#[1, 5, 0, 6, 2, 4, 3], #[2, 0, 4, 6, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 1722710
  destination := 44476
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 133462
  destination := 6821
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 657750
  destination := 43814
  witness := ⟨#[0, 4, 3, 2, 1, 6, 5], #[0, 4, 3, 2, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 1182038
  destination := 43888
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1706326
  destination := 44472
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 526678
  destination := 6826
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1575254
  destination := 44337
  witness := ⟨#[1, 5, 0, 6, 2, 4, 3], #[2, 0, 4, 6, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1050966
  destination := 39524
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 3
  source := 185
  destination := 185
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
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
  source := 8825
  destination := 762
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 9065
  destination := 923
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 9081
  destination := 1781
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 10857
  destination := 1780
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 10873
  destination := 1788
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 11113
  destination := 5873
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 11129
  destination := 5875
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 25193
  destination := 1881
  witness := ⟨#[3, 1, 5, 0, 2, 4], #[3, 1, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 4
  source := 25209
  destination := 5941
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 4
  source := 25449
  destination := 1885
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 4
  source := 25465
  destination := 5943
  witness := ⟨#[1, 2, 4, 3, 5, 0], #[5, 0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 4
  source := 27241
  destination := 5948
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 4
  source := 27257
  destination := 5949
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 4
  source := 27497
  destination := 5950
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 4
  source := 27513
  destination := 5951
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 4
  source := 633
  destination := 633
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 4
  source := 889
  destination := 761
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 4
  source := 2681
  destination := 762
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 4
  source := 2937
  destination := 1781
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 4
  source := 17017
  destination := 5907
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 4
  source := 17273
  destination := 5911
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 4
  source := 19065
  destination := 5941
  witness := ⟨#[2, 1, 0, 5, 4, 3], #[2, 1, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 4
  source := 19321
  destination := 5943
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 4
  source := 873
  destination := 663
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove115 : CheckedMaskMove where
  level := 4
  source := 2921
  destination := 923
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove116 : CheckedMaskMove where
  level := 4
  source := 17257
  destination := 926
  witness := ⟨#[4, 0, 2, 3, 1, 5], #[1, 4, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove117 : CheckedMaskMove where
  level := 4
  source := 19305
  destination := 1885
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove118 : CheckedMaskMove where
  level := 4
  source := 2665
  destination := 694
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove119 : CheckedMaskMove where
  level := 4
  source := 19049
  destination := 1881
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove120 : CheckedMaskMove where
  level := 4
  source := 17001
  destination := 760
  witness := ⟨#[4, 1, 2, 3, 0, 5], #[4, 1, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove121 : CheckedMaskMove where
  level := 5
  source := 1052022
  destination := 41958
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove122 : CheckedMaskMove where
  level := 5
  source := 1068406
  destination := 44006
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove123 : CheckedMaskMove where
  level := 5
  source := 19798
  destination := 6890
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove124 : CheckedMaskMove where
  level := 5
  source := 150870
  destination := 39658
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (3340369) 67108864, #[(⟨5, 59, 1, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 59, 1, 5, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 691, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 759, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 8, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01225, maskMove0), (EN.Certificate.SharedKeys.v04923, maskMove1), (EN.Certificate.SharedKeys.v05292, maskMove2), (EN.Certificate.SharedKeys.v05347, maskMove3), (EN.Certificate.SharedKeys.v05936, maskMove4), (EN.Certificate.SharedKeys.v08264, maskMove5), (EN.Certificate.SharedKeys.v08413, maskMove6), (EN.Certificate.SharedKeys.v08742, maskMove7), (EN.Certificate.SharedKeys.v08997, maskMove8), (EN.Certificate.SharedKeys.v08280, maskMove9), (EN.Certificate.SharedKeys.v08776, maskMove10), (EN.Certificate.SharedKeys.v08425, maskMove11), (EN.Certificate.SharedKeys.v09015, maskMove12), (EN.Certificate.SharedKeys.v10394, maskMove13), (EN.Certificate.SharedKeys.v10679, maskMove14), (EN.Certificate.SharedKeys.v10692, maskMove15), (EN.Certificate.SharedKeys.v10912, maskMove16)]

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
  replayPatternAt 3 ⟨59, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (1278369) 67108864, #[(⟨5, 59, 1, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 59, 1, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 694, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 761, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1881, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1883, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1915, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 8, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01221, maskMove0), (EN.Certificate.SharedKeys.v05165, maskMove17), (EN.Certificate.SharedKeys.v06151, maskMove18), (EN.Certificate.SharedKeys.v05631, maskMove19), (EN.Certificate.SharedKeys.v06572, maskMove20), (EN.Certificate.SharedKeys.v08280, maskMove9), (EN.Certificate.SharedKeys.v08776, maskMove10), (EN.Certificate.SharedKeys.v08425, maskMove11), (EN.Certificate.SharedKeys.v09015, maskMove12), (EN.Certificate.SharedKeys.v09555, maskMove21), (EN.Certificate.SharedKeys.v09695, maskMove22), (EN.Certificate.SharedKeys.v09687, maskMove23), (EN.Certificate.SharedKeys.v10266, maskMove24), (EN.Certificate.SharedKeys.v10394, maskMove13), (EN.Certificate.SharedKeys.v10679, maskMove14), (EN.Certificate.SharedKeys.v10692, maskMove15), (EN.Certificate.SharedKeys.v10912, maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-486839) 16777216, #[(⟨6, 694, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2422, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2937, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05128, maskMove25), (EN.Certificate.SharedKeys.v16290, maskMove26), (EN.Certificate.SharedKeys.v16944, maskMove27), (EN.Certificate.SharedKeys.v17041, maskMove28), (EN.Certificate.SharedKeys.v18531, maskMove29), (EN.Certificate.SharedKeys.v18123, maskMove30), (EN.Certificate.SharedKeys.v18862, maskMove31), (EN.Certificate.SharedKeys.v21968, maskMove32), (EN.Certificate.SharedKeys.v22590, maskMove33), (EN.Certificate.SharedKeys.v18233, maskMove34), (EN.Certificate.SharedKeys.v22200, maskMove35), (EN.Certificate.SharedKeys.v19073, maskMove36), (EN.Certificate.SharedKeys.v22776, maskMove37), (EN.Certificate.SharedKeys.v25680, maskMove38), (EN.Certificate.SharedKeys.v25889, maskMove39), (EN.Certificate.SharedKeys.v26040, maskMove40), (EN.Certificate.SharedKeys.v26800, maskMove41), (EN.Certificate.SharedKeys.v24150, maskMove42), (EN.Certificate.SharedKeys.v24218, maskMove43), (EN.Certificate.SharedKeys.v24736, maskMove44), (EN.Certificate.SharedKeys.v26434, maskMove45), (EN.Certificate.SharedKeys.v26500, maskMove46), (EN.Certificate.SharedKeys.v26610, maskMove47), (EN.Certificate.SharedKeys.v28121, maskMove48), (EN.Certificate.SharedKeys.v28243, maskMove49), (EN.Certificate.SharedKeys.v27432, maskMove50), (EN.Certificate.SharedKeys.v28300, maskMove51), (EN.Certificate.SharedKeys.v27741, maskMove52), (EN.Certificate.SharedKeys.v28420, maskMove53), (EN.Certificate.SharedKeys.v28520, maskMove54), (EN.Certificate.SharedKeys.v28641, maskMove55), (EN.Certificate.SharedKeys.v28762, maskMove56), (EN.Certificate.SharedKeys.v28906, maskMove57)]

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
  replayPatternAt 4 ⟨694, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (649881) 67108864, #[(⟨6, 694, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2546, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6890, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05127, maskMove25), (EN.Certificate.SharedKeys.v16418, maskMove58), (EN.Certificate.SharedKeys.v16944, maskMove27), (EN.Certificate.SharedKeys.v18390, maskMove59), (EN.Certificate.SharedKeys.v18531, maskMove29), (EN.Certificate.SharedKeys.v18434, maskMove60), (EN.Certificate.SharedKeys.v18862, maskMove31), (EN.Certificate.SharedKeys.v22526, maskMove61), (EN.Certificate.SharedKeys.v22590, maskMove33), (EN.Certificate.SharedKeys.v22059, maskMove62), (EN.Certificate.SharedKeys.v22200, maskMove35), (EN.Certificate.SharedKeys.v22687, maskMove63), (EN.Certificate.SharedKeys.v22776, maskMove37), (EN.Certificate.SharedKeys.v25842, maskMove64), (EN.Certificate.SharedKeys.v25889, maskMove39), (EN.Certificate.SharedKeys.v26734, maskMove65), (EN.Certificate.SharedKeys.v26800, maskMove41), (EN.Certificate.SharedKeys.v22151, maskMove66), (EN.Certificate.SharedKeys.v24218, maskMove43), (EN.Certificate.SharedKeys.v25743, maskMove67), (EN.Certificate.SharedKeys.v26434, maskMove45), (EN.Certificate.SharedKeys.v26072, maskMove68), (EN.Certificate.SharedKeys.v26610, maskMove47), (EN.Certificate.SharedKeys.v28177, maskMove69), (EN.Certificate.SharedKeys.v28243, maskMove49), (EN.Certificate.SharedKeys.v28269, maskMove70), (EN.Certificate.SharedKeys.v28300, maskMove51), (EN.Certificate.SharedKeys.v28354, maskMove71), (EN.Certificate.SharedKeys.v28420, maskMove53), (EN.Certificate.SharedKeys.v28575, maskMove72), (EN.Certificate.SharedKeys.v28641, maskMove55), (EN.Certificate.SharedKeys.v28828, maskMove73), (EN.Certificate.SharedKeys.v28906, maskMove57)]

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
  replayPatternAt 4 ⟨694, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-820643) 67108864, #[(⟨6, 694, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2859, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2937, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6890, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05126, maskMove25), (EN.Certificate.SharedKeys.v16704, maskMove74), (EN.Certificate.SharedKeys.v17041, maskMove28), (EN.Certificate.SharedKeys.v18390, maskMove59), (EN.Certificate.SharedKeys.v18531, maskMove29), (EN.Certificate.SharedKeys.v21832, maskMove75), (EN.Certificate.SharedKeys.v21968, maskMove32), (EN.Certificate.SharedKeys.v22526, maskMove61), (EN.Certificate.SharedKeys.v22590, maskMove33), (EN.Certificate.SharedKeys.v18946, maskMove76), (EN.Certificate.SharedKeys.v19073, maskMove36), (EN.Certificate.SharedKeys.v22687, maskMove63), (EN.Certificate.SharedKeys.v22776, maskMove37), (EN.Certificate.SharedKeys.v25994, maskMove77), (EN.Certificate.SharedKeys.v26040, maskMove40), (EN.Certificate.SharedKeys.v26734, maskMove65), (EN.Certificate.SharedKeys.v26800, maskMove41), (EN.Certificate.SharedKeys.v24492, maskMove78), (EN.Certificate.SharedKeys.v24736, maskMove44), (EN.Certificate.SharedKeys.v25743, maskMove67), (EN.Certificate.SharedKeys.v26434, maskMove45), (EN.Certificate.SharedKeys.v28087, maskMove79), (EN.Certificate.SharedKeys.v28121, maskMove48), (EN.Certificate.SharedKeys.v28177, maskMove69), (EN.Certificate.SharedKeys.v28243, maskMove49), (EN.Certificate.SharedKeys.v27485, maskMove80), (EN.Certificate.SharedKeys.v27741, maskMove52), (EN.Certificate.SharedKeys.v28354, maskMove71), (EN.Certificate.SharedKeys.v28420, maskMove53), (EN.Certificate.SharedKeys.v28696, maskMove81), (EN.Certificate.SharedKeys.v28762, maskMove56), (EN.Certificate.SharedKeys.v28828, maskMove73), (EN.Certificate.SharedKeys.v28906, maskMove57)]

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
  replayPatternAt 4 ⟨694, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (885085) 33554432, #[(⟨6, 694, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6821, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05125, maskMove25), (EN.Certificate.SharedKeys.v17927, maskMove82), (EN.Certificate.SharedKeys.v18123, maskMove30), (EN.Certificate.SharedKeys.v18434, maskMove60), (EN.Certificate.SharedKeys.v18862, maskMove31), (EN.Certificate.SharedKeys.v21832, maskMove75), (EN.Certificate.SharedKeys.v21968, maskMove32), (EN.Certificate.SharedKeys.v22526, maskMove61), (EN.Certificate.SharedKeys.v22590, maskMove33), (EN.Certificate.SharedKeys.v25627, maskMove83), (EN.Certificate.SharedKeys.v25680, maskMove38), (EN.Certificate.SharedKeys.v25842, maskMove64), (EN.Certificate.SharedKeys.v25889, maskMove39), (EN.Certificate.SharedKeys.v25994, maskMove77), (EN.Certificate.SharedKeys.v26040, maskMove40), (EN.Certificate.SharedKeys.v26734, maskMove65), (EN.Certificate.SharedKeys.v26800, maskMove41), (EN.Certificate.SharedKeys.v25960, maskMove84), (EN.Certificate.SharedKeys.v26500, maskMove46), (EN.Certificate.SharedKeys.v26072, maskMove68), (EN.Certificate.SharedKeys.v26610, maskMove47), (EN.Certificate.SharedKeys.v28087, maskMove79), (EN.Certificate.SharedKeys.v28121, maskMove48), (EN.Certificate.SharedKeys.v28177, maskMove69), (EN.Certificate.SharedKeys.v28243, maskMove49), (EN.Certificate.SharedKeys.v28465, maskMove85), (EN.Certificate.SharedKeys.v28520, maskMove54), (EN.Certificate.SharedKeys.v28575, maskMove72), (EN.Certificate.SharedKeys.v28641, maskMove55), (EN.Certificate.SharedKeys.v28696, maskMove81), (EN.Certificate.SharedKeys.v28762, maskMove56), (EN.Certificate.SharedKeys.v28828, maskMove73), (EN.Certificate.SharedKeys.v28906, maskMove57)]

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
  replayPatternAt 4 ⟨694, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-130223) 33554432, #[(⟨6, 694, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 2, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6826, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43814, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05124, maskMove25), (EN.Certificate.SharedKeys.v18002, maskMove86), (EN.Certificate.SharedKeys.v18233, maskMove34), (EN.Certificate.SharedKeys.v22059, maskMove62), (EN.Certificate.SharedKeys.v22200, maskMove35), (EN.Certificate.SharedKeys.v18946, maskMove76), (EN.Certificate.SharedKeys.v19073, maskMove36), (EN.Certificate.SharedKeys.v22687, maskMove63), (EN.Certificate.SharedKeys.v22776, maskMove37), (EN.Certificate.SharedKeys.v25627, maskMove83), (EN.Certificate.SharedKeys.v25680, maskMove38), (EN.Certificate.SharedKeys.v25842, maskMove64), (EN.Certificate.SharedKeys.v25889, maskMove39), (EN.Certificate.SharedKeys.v25994, maskMove77), (EN.Certificate.SharedKeys.v26040, maskMove40), (EN.Certificate.SharedKeys.v26734, maskMove65), (EN.Certificate.SharedKeys.v26800, maskMove41), (EN.Certificate.SharedKeys.v27406, maskMove87), (EN.Certificate.SharedKeys.v27432, maskMove50), (EN.Certificate.SharedKeys.v28269, maskMove70), (EN.Certificate.SharedKeys.v28300, maskMove51), (EN.Certificate.SharedKeys.v27485, maskMove80), (EN.Certificate.SharedKeys.v27741, maskMove52), (EN.Certificate.SharedKeys.v28354, maskMove71), (EN.Certificate.SharedKeys.v28420, maskMove53), (EN.Certificate.SharedKeys.v28465, maskMove85), (EN.Certificate.SharedKeys.v28520, maskMove54), (EN.Certificate.SharedKeys.v28575, maskMove72), (EN.Certificate.SharedKeys.v28641, maskMove55), (EN.Certificate.SharedKeys.v28696, maskMove81), (EN.Certificate.SharedKeys.v28762, maskMove56), (EN.Certificate.SharedKeys.v28828, maskMove73), (EN.Certificate.SharedKeys.v28906, maskMove57)]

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
  replayPatternAt 4 ⟨694, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-1172311) 67108864, #[(⟨6, 694, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39524, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43888, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05123, maskMove25), (EN.Certificate.SharedKeys.v21790, maskMove88), (EN.Certificate.SharedKeys.v24150, maskMove42), (EN.Certificate.SharedKeys.v22151, maskMove66), (EN.Certificate.SharedKeys.v24218, maskMove43), (EN.Certificate.SharedKeys.v24492, maskMove78), (EN.Certificate.SharedKeys.v24736, maskMove44), (EN.Certificate.SharedKeys.v25743, maskMove67), (EN.Certificate.SharedKeys.v26434, maskMove45), (EN.Certificate.SharedKeys.v25960, maskMove84), (EN.Certificate.SharedKeys.v26500, maskMove46), (EN.Certificate.SharedKeys.v26072, maskMove68), (EN.Certificate.SharedKeys.v26610, maskMove47), (EN.Certificate.SharedKeys.v28087, maskMove79), (EN.Certificate.SharedKeys.v28121, maskMove48), (EN.Certificate.SharedKeys.v28177, maskMove69), (EN.Certificate.SharedKeys.v28243, maskMove49), (EN.Certificate.SharedKeys.v27406, maskMove87), (EN.Certificate.SharedKeys.v27432, maskMove50), (EN.Certificate.SharedKeys.v28269, maskMove70), (EN.Certificate.SharedKeys.v28300, maskMove51), (EN.Certificate.SharedKeys.v27485, maskMove80), (EN.Certificate.SharedKeys.v27741, maskMove52), (EN.Certificate.SharedKeys.v28354, maskMove71), (EN.Certificate.SharedKeys.v28420, maskMove53), (EN.Certificate.SharedKeys.v28465, maskMove85), (EN.Certificate.SharedKeys.v28520, maskMove54), (EN.Certificate.SharedKeys.v28575, maskMove72), (EN.Certificate.SharedKeys.v28641, maskMove55), (EN.Certificate.SharedKeys.v28696, maskMove81), (EN.Certificate.SharedKeys.v28762, maskMove56), (EN.Certificate.SharedKeys.v28828, maskMove73), (EN.Certificate.SharedKeys.v28906, maskMove57)]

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
  replayPatternAt 3 ⟨185, (0, 4), (2, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-961189) 16777216, #[(⟨5, 185, 3, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 185, 3, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 694, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 7, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1788, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5873, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 8, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5948, 8, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 8, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5950, 8, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 8, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01943, maskMove89), (EN.Certificate.SharedKeys.v05135, maskMove90), (EN.Certificate.SharedKeys.v06317, maskMove91), (EN.Certificate.SharedKeys.v07207, maskMove92), (EN.Certificate.SharedKeys.v08800, maskMove93), (EN.Certificate.SharedKeys.v08580, maskMove94), (EN.Certificate.SharedKeys.v09133, maskMove95), (EN.Certificate.SharedKeys.v11979, maskMove96), (EN.Certificate.SharedKeys.v12081, maskMove97), (EN.Certificate.SharedKeys.v09592, maskMove98), (EN.Certificate.SharedKeys.v12581, maskMove99), (EN.Certificate.SharedKeys.v10028, maskMove100), (EN.Certificate.SharedKeys.v12744, maskMove101), (EN.Certificate.SharedKeys.v12824, maskMove102), (EN.Certificate.SharedKeys.v13000, maskMove103), (EN.Certificate.SharedKeys.v13133, maskMove104), (EN.Certificate.SharedKeys.v13359, maskMove105)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 4), (2, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-2188457) 67108864, #[(⟨5, 185, 3, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 185, 3, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 633, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1788, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5907, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 8, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5941, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 8, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 8, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 8, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01951, maskMove89), (EN.Certificate.SharedKeys.v04535, maskMove106), (EN.Certificate.SharedKeys.v06159, maskMove107), (EN.Certificate.SharedKeys.v06315, maskMove108), (EN.Certificate.SharedKeys.v08798, maskMove109), (EN.Certificate.SharedKeys.v06317, maskMove91), (EN.Certificate.SharedKeys.v08800, maskMove93), (EN.Certificate.SharedKeys.v09133, maskMove95), (EN.Certificate.SharedKeys.v12081, maskMove97), (EN.Certificate.SharedKeys.v12315, maskMove110), (EN.Certificate.SharedKeys.v12418, maskMove111), (EN.Certificate.SharedKeys.v12579, maskMove112), (EN.Certificate.SharedKeys.v12743, maskMove113), (EN.Certificate.SharedKeys.v12581, maskMove99), (EN.Certificate.SharedKeys.v12744, maskMove101), (EN.Certificate.SharedKeys.v13000, maskMove103), (EN.Certificate.SharedKeys.v13359, maskMove105)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 4), (2, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-50253) 1048576, #[(⟨5, 185, 3, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 185, 3, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 663, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 923, 7, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5873, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 4, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 926, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 8, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 8, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 8, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 8, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 8, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01947, maskMove89), (EN.Certificate.SharedKeys.v04843, maskMove114), (EN.Certificate.SharedKeys.v06159, maskMove107), (EN.Certificate.SharedKeys.v07204, maskMove115), (EN.Certificate.SharedKeys.v08798, maskMove109), (EN.Certificate.SharedKeys.v07207, maskMove92), (EN.Certificate.SharedKeys.v08800, maskMove93), (EN.Certificate.SharedKeys.v11979, maskMove96), (EN.Certificate.SharedKeys.v12081, maskMove97), (EN.Certificate.SharedKeys.v07289, maskMove116), (EN.Certificate.SharedKeys.v12418, maskMove111), (EN.Certificate.SharedKeys.v10024, maskMove117), (EN.Certificate.SharedKeys.v12743, maskMove113), (EN.Certificate.SharedKeys.v10028, maskMove100), (EN.Certificate.SharedKeys.v12744, maskMove101), (EN.Certificate.SharedKeys.v13133, maskMove104), (EN.Certificate.SharedKeys.v13359, maskMove105)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 4), (2, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-5606943) 67108864, #[(⟨5, 185, 3, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 185, 3, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 694, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1780, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1788, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5873, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 4, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 8, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 8, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 8, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 8, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 8, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01944, maskMove89), (EN.Certificate.SharedKeys.v05132, maskMove118), (EN.Certificate.SharedKeys.v06315, maskMove108), (EN.Certificate.SharedKeys.v07204, maskMove115), (EN.Certificate.SharedKeys.v08798, maskMove109), (EN.Certificate.SharedKeys.v08580, maskMove94), (EN.Certificate.SharedKeys.v09133, maskMove95), (EN.Certificate.SharedKeys.v11979, maskMove96), (EN.Certificate.SharedKeys.v12081, maskMove97), (EN.Certificate.SharedKeys.v09587, maskMove119), (EN.Certificate.SharedKeys.v12579, maskMove112), (EN.Certificate.SharedKeys.v10024, maskMove117), (EN.Certificate.SharedKeys.v12743, maskMove113), (EN.Certificate.SharedKeys.v12824, maskMove102), (EN.Certificate.SharedKeys.v13000, maskMove103), (EN.Certificate.SharedKeys.v13133, maskMove104), (EN.Certificate.SharedKeys.v13359, maskMove105)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 4), (2, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-505315) 67108864, #[(⟨5, 185, 3, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 185, 3, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 760, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 926, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 8, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 8, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 8, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 8, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 8, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 8, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 8, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01942, maskMove89), (EN.Certificate.SharedKeys.v05996, maskMove120), (EN.Certificate.SharedKeys.v12315, maskMove110), (EN.Certificate.SharedKeys.v07289, maskMove116), (EN.Certificate.SharedKeys.v12418, maskMove111), (EN.Certificate.SharedKeys.v09587, maskMove119), (EN.Certificate.SharedKeys.v12579, maskMove112), (EN.Certificate.SharedKeys.v10024, maskMove117), (EN.Certificate.SharedKeys.v12743, maskMove113), (EN.Certificate.SharedKeys.v09592, maskMove98), (EN.Certificate.SharedKeys.v12581, maskMove99), (EN.Certificate.SharedKeys.v10028, maskMove100), (EN.Certificate.SharedKeys.v12744, maskMove101), (EN.Certificate.SharedKeys.v12824, maskMove102), (EN.Certificate.SharedKeys.v13000, maskMove103), (EN.Certificate.SharedKeys.v13133, maskMove104), (EN.Certificate.SharedKeys.v13359, maskMove105)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (68723) 33554432, #[(⟨6, 694, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 2, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2422, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2937, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6830, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05135, maskMove25), (EN.Certificate.SharedKeys.v16291, maskMove26), (EN.Certificate.SharedKeys.v16946, maskMove27), (EN.Certificate.SharedKeys.v17044, maskMove28), (EN.Certificate.SharedKeys.v18533, maskMove29), (EN.Certificate.SharedKeys.v18124, maskMove30), (EN.Certificate.SharedKeys.v18863, maskMove31), (EN.Certificate.SharedKeys.v21969, maskMove32), (EN.Certificate.SharedKeys.v22591, maskMove33), (EN.Certificate.SharedKeys.v18235, maskMove34), (EN.Certificate.SharedKeys.v22203, maskMove35), (EN.Certificate.SharedKeys.v19076, maskMove36), (EN.Certificate.SharedKeys.v22780, maskMove37), (EN.Certificate.SharedKeys.v25681, maskMove38), (EN.Certificate.SharedKeys.v25890, maskMove39), (EN.Certificate.SharedKeys.v26042, maskMove40), (EN.Certificate.SharedKeys.v26801, maskMove41), (EN.Certificate.SharedKeys.v24156, maskMove42), (EN.Certificate.SharedKeys.v24223, maskMove121), (EN.Certificate.SharedKeys.v24739, maskMove44), (EN.Certificate.SharedKeys.v26440, maskMove122), (EN.Certificate.SharedKeys.v26508, maskMove46), (EN.Certificate.SharedKeys.v26618, maskMove47), (EN.Certificate.SharedKeys.v28122, maskMove48), (EN.Certificate.SharedKeys.v28244, maskMove49), (EN.Certificate.SharedKeys.v27434, maskMove50), (EN.Certificate.SharedKeys.v28302, maskMove51), (EN.Certificate.SharedKeys.v27743, maskMove52), (EN.Certificate.SharedKeys.v28421, maskMove53), (EN.Certificate.SharedKeys.v28521, maskMove54), (EN.Certificate.SharedKeys.v28642, maskMove55), (EN.Certificate.SharedKeys.v28763, maskMove56), (EN.Certificate.SharedKeys.v28907, maskMove57)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (1725213) 67108864, #[(⟨6, 694, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2546, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2926, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6890, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6892, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7086, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41958, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05134, maskMove25), (EN.Certificate.SharedKeys.v16424, maskMove58), (EN.Certificate.SharedKeys.v16946, maskMove27), (EN.Certificate.SharedKeys.v18397, maskMove123), (EN.Certificate.SharedKeys.v18533, maskMove29), (EN.Certificate.SharedKeys.v18447, maskMove60), (EN.Certificate.SharedKeys.v18863, maskMove31), (EN.Certificate.SharedKeys.v22534, maskMove124), (EN.Certificate.SharedKeys.v22591, maskMove33), (EN.Certificate.SharedKeys.v22061, maskMove62), (EN.Certificate.SharedKeys.v22203, maskMove35), (EN.Certificate.SharedKeys.v22690, maskMove63), (EN.Certificate.SharedKeys.v22780, maskMove37), (EN.Certificate.SharedKeys.v25843, maskMove64), (EN.Certificate.SharedKeys.v25890, maskMove39), (EN.Certificate.SharedKeys.v26735, maskMove65), (EN.Certificate.SharedKeys.v26801, maskMove41), (EN.Certificate.SharedKeys.v22164, maskMove66), (EN.Certificate.SharedKeys.v24223, maskMove121), (EN.Certificate.SharedKeys.v25758, maskMove67), (EN.Certificate.SharedKeys.v26440, maskMove122), (EN.Certificate.SharedKeys.v26079, maskMove68), (EN.Certificate.SharedKeys.v26618, maskMove47), (EN.Certificate.SharedKeys.v28178, maskMove69), (EN.Certificate.SharedKeys.v28244, maskMove49), (EN.Certificate.SharedKeys.v28271, maskMove70), (EN.Certificate.SharedKeys.v28302, maskMove51), (EN.Certificate.SharedKeys.v28355, maskMove71), (EN.Certificate.SharedKeys.v28421, maskMove53), (EN.Certificate.SharedKeys.v28576, maskMove72), (EN.Certificate.SharedKeys.v28642, maskMove55), (EN.Certificate.SharedKeys.v28829, maskMove73), (EN.Certificate.SharedKeys.v28907, maskMove57)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨694, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-165965) 8388608, #[(⟨6, 694, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 694, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2859, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2937, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6890, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39526, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39534, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39658, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7089, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42221, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44006, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44460, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44461, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44476, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44477, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44478, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05133, maskMove25), (EN.Certificate.SharedKeys.v16718, maskMove74), (EN.Certificate.SharedKeys.v17044, maskMove28), (EN.Certificate.SharedKeys.v18397, maskMove123), (EN.Certificate.SharedKeys.v18533, maskMove29), (EN.Certificate.SharedKeys.v21833, maskMove75), (EN.Certificate.SharedKeys.v21969, maskMove32), (EN.Certificate.SharedKeys.v22534, maskMove124), (EN.Certificate.SharedKeys.v22591, maskMove33), (EN.Certificate.SharedKeys.v18948, maskMove76), (EN.Certificate.SharedKeys.v19076, maskMove36), (EN.Certificate.SharedKeys.v22690, maskMove63), (EN.Certificate.SharedKeys.v22780, maskMove37), (EN.Certificate.SharedKeys.v25998, maskMove77), (EN.Certificate.SharedKeys.v26042, maskMove40), (EN.Certificate.SharedKeys.v26735, maskMove65), (EN.Certificate.SharedKeys.v26801, maskMove41), (EN.Certificate.SharedKeys.v24512, maskMove78), (EN.Certificate.SharedKeys.v24739, maskMove44), (EN.Certificate.SharedKeys.v25758, maskMove67), (EN.Certificate.SharedKeys.v26440, maskMove122), (EN.Certificate.SharedKeys.v28088, maskMove79), (EN.Certificate.SharedKeys.v28122, maskMove48), (EN.Certificate.SharedKeys.v28178, maskMove69), (EN.Certificate.SharedKeys.v28244, maskMove49), (EN.Certificate.SharedKeys.v27502, maskMove80), (EN.Certificate.SharedKeys.v27743, maskMove52), (EN.Certificate.SharedKeys.v28355, maskMove71), (EN.Certificate.SharedKeys.v28421, maskMove53), (EN.Certificate.SharedKeys.v28697, maskMove81), (EN.Certificate.SharedKeys.v28763, maskMove56), (EN.Certificate.SharedKeys.v28829, maskMove73), (EN.Certificate.SharedKeys.v28907, maskMove57)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05040
end
