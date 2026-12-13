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
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760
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
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P032
public import ENReplay.Keys.P034
public import ENReplay.Keys.P037
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import ENReplay.Keys.P043
public import ENReplay.Keys.P044
public import ENReplay.Keys.P045
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P050
public import ENReplay.Keys.P051
public import ENReplay.Keys.P052
public import ENReplay.Keys.P053

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows06720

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
  source := 43
  destination := 15
  witness := ⟨#[1, 2, 0, 3], #[2, 0, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 2
  source := 47
  destination := 31
  witness := ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 2
  source := 59
  destination := 31
  witness := ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩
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
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 3
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 3
  source := 95
  destination := 63
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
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
  source := 351
  destination := 191
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 3
  source := 543
  destination := 207
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 3
  source := 607
  destination := 223
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 3
  source := 799
  destination := 223
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 3
  source := 863
  destination := 255
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 3
  source := 87
  destination := 59
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 3
  source := 343
  destination := 187
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 3
  source := 599
  destination := 221
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 3
  source := 855
  destination := 254
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 3
  source := 279
  destination := 59
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 3
  source := 791
  destination := 221
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 3
  source := 535
  destination := 185
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 3
  source := 185
  destination := 185
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 17001
  destination := 760
  witness := ⟨#[4, 1, 2, 3, 0, 5], #[4, 1, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 17017
  destination := 5907
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 17257
  destination := 926
  witness := ⟨#[4, 0, 2, 3, 1, 5], #[1, 4, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 17273
  destination := 5911
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 19049
  destination := 1881
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 19065
  destination := 5941
  witness := ⟨#[2, 1, 0, 5, 4, 3], #[2, 1, 0, 5, 4, 3]⟩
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
  source := 19321
  destination := 5943
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 25193
  destination := 1881
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 4
  source := 25209
  destination := 5941
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 4
  source := 25449
  destination := 1885
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 4
  source := 25465
  destination := 5943
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 4
  source := 27241
  destination := 5948
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 4
  source := 27257
  destination := 5949
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 4
  source := 27497
  destination := 5950
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 4
  source := 27513
  destination := 5951
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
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
  source := 889
  destination := 761
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 4
  source := 2921
  destination := 923
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 4
  source := 2937
  destination := 1781
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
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
  source := 9081
  destination := 1781
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 4
  source := 11113
  destination := 5873
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 4
  source := 11129
  destination := 5875
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 4
  source := 2665
  destination := 694
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 4
  source := 2681
  destination := 762
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 4
  source := 10857
  destination := 1780
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 4
  source := 10873
  destination := 1788
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 4
  source := 8809
  destination := 694
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 4
  source := 8825
  destination := 762
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 4
  source := 633
  destination := 633
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 4
  source := 760
  destination := 760
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 2552
  destination := 2552
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 3576
  destination := 3064
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 18936
  destination := 6904
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 19960
  destination := 7156
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 133624
  destination := 6904
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 134648
  destination := 7156
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 150008
  destination := 39672
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 151032
  destination := 39922
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 526840
  destination := 39537
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 527864
  destination := 41964
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 543224
  destination := 43884
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 544248
  destination := 44012
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 657912
  destination := 43884
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 658936
  destination := 44012
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 674296
  destination := 48049
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 675320
  destination := 48113
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1051128
  destination := 42418
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1052152
  destination := 42422
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1067512
  destination := 44466
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1068536
  destination := 44470
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1182200
  destination := 44466
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1183224
  destination := 44470
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1198584
  destination := 48561
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1199608
  destination := 48625
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1575416
  destination := 48689
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1576440
  destination := 48691
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1591800
  destination := 48693
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 1592824
  destination := 48695
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 1706488
  destination := 48693
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 1707512
  destination := 48695
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 1722872
  destination := 48701
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1723896
  destination := 48703
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 3544
  destination := 2862
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 19928
  destination := 7152
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 134616
  destination := 7152
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 151000
  destination := 39920
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 527832
  destination := 41954
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 544216
  destination := 44008
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 658904
  destination := 44008
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 675288
  destination := 48112
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 1052120
  destination := 42108
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 1068504
  destination := 44342
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 1183192
  destination := 44342
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 1199576
  destination := 48624
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 1576408
  destination := 48690
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 1592792
  destination := 48694
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 1707480
  destination := 48694
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 5
  source := 1723864
  destination := 48702
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 5
  source := 18904
  destination := 6826
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 5
  source := 149976
  destination := 39664
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 5
  source := 543192
  destination := 42220
  witness := ⟨#[2, 3, 0, 4, 1, 5, 6], #[2, 4, 0, 1, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 5
  source := 674264
  destination := 48048
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 5
  source := 1067480
  destination := 44337
  witness := ⟨#[2, 0, 1, 6, 5, 3, 4], #[1, 2, 0, 5, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 5
  source := 1198552
  destination := 48560
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 5
  source := 1591768
  destination := 48692
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 5
  source := 1722840
  destination := 48700
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 5
  source := 133592
  destination := 6826
  witness := ⟨#[1, 2, 4, 0, 3, 5, 6], #[3, 0, 1, 4, 2, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 5
  source := 657880
  destination := 42220
  witness := ⟨#[2, 3, 4, 0, 1, 5, 6], #[3, 4, 0, 1, 2, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 5
  source := 1182168
  destination := 44337
  witness := ⟨#[2, 0, 6, 1, 5, 3, 4], #[1, 3, 0, 5, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 5
  source := 1706456
  destination := 48692
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 5
  source := 526808
  destination := 39459
  witness := ⟨#[1, 2, 3, 4, 0, 5, 6], #[4, 0, 1, 2, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove115 : CheckedMaskMove where
  level := 5
  source := 1575384
  destination := 40498
  witness := ⟨#[5, 2, 3, 4, 0, 1, 6], #[4, 5, 1, 2, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove116 : CheckedMaskMove where
  level := 5
  source := 1051096
  destination := 39536
  witness := ⟨#[5, 2, 3, 4, 1, 0, 6], #[5, 4, 1, 2, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 1), #[0, 1, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-3084933) 67108864, #[(⟨3, 7, 0, 0, #[0, 1, 0]⟩, 1), (⟨3, 7, 0, 0, #[0, 1, 1]⟩, -1), (⟨4, 15, 3, 3, #[0, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 1, 0]⟩, -1), (⟨4, 63, 0, 0, #[0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00075, maskMove0), (EN.Certificate.SharedKeys.v00450, maskMove1), (EN.Certificate.SharedKeys.v00579, maskMove2), (EN.Certificate.SharedKeys.v00595, maskMove3), (EN.Certificate.SharedKeys.v00683, maskMove4)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-259685) 33554432, #[(⟨4, 15, 0, 0, #[0, 0, 0, 1]⟩, 1), (⟨4, 15, 0, 0, #[1, 0, 0, 1]⟩, -1), (⟨5, 31, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 63, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 191, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 207, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00290, maskMove5), (EN.Certificate.SharedKeys.v00877, maskMove6), (EN.Certificate.SharedKeys.v01447, maskMove7), (EN.Certificate.SharedKeys.v01521, maskMove8), (EN.Certificate.SharedKeys.v02277, maskMove9), (EN.Certificate.SharedKeys.v02423, maskMove10), (EN.Certificate.SharedKeys.v02788, maskMove11), (EN.Certificate.SharedKeys.v02925, maskMove12), (EN.Certificate.SharedKeys.v03336, maskMove13)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-296853) 33554432, #[(⟨4, 15, 0, 0, #[0, 0, 0, 1]⟩, 1), (⟨4, 15, 0, 0, #[0, 1, 0, 1]⟩, -1), (⟨5, 59, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 63, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 191, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00280, maskMove5), (EN.Certificate.SharedKeys.v01108, maskMove14), (EN.Certificate.SharedKeys.v01447, maskMove7), (EN.Certificate.SharedKeys.v02029, maskMove15), (EN.Certificate.SharedKeys.v02277, maskMove9), (EN.Certificate.SharedKeys.v02555, maskMove16), (EN.Certificate.SharedKeys.v02788, maskMove11), (EN.Certificate.SharedKeys.v03090, maskMove17), (EN.Certificate.SharedKeys.v03336, maskMove13)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (979249) 67108864, #[(⟨4, 15, 0, 0, #[0, 0, 0, 1]⟩, 1), (⟨4, 15, 0, 0, #[0, 0, 1, 1]⟩, -1), (⟨5, 59, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 191, 0, 0, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00274, maskMove5), (EN.Certificate.SharedKeys.v01163, maskMove18), (EN.Certificate.SharedKeys.v01521, maskMove8), (EN.Certificate.SharedKeys.v02029, maskMove15), (EN.Certificate.SharedKeys.v02277, maskMove9), (EN.Certificate.SharedKeys.v02720, maskMove19), (EN.Certificate.SharedKeys.v02925, maskMove12), (EN.Certificate.SharedKeys.v03090, maskMove17), (EN.Certificate.SharedKeys.v03336, maskMove13)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 1), #[0, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-1266981) 33554432, #[(⟨4, 15, 0, 0, #[0, 0, 0, 1]⟩, 1), (⟨4, 15, 0, 0, #[0, 0, 0, 2]⟩, -1), (⟨5, 185, 4, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00271, maskMove5), (EN.Certificate.SharedKeys.v01969, maskMove20), (EN.Certificate.SharedKeys.v02423, maskMove10), (EN.Certificate.SharedKeys.v02555, maskMove16), (EN.Certificate.SharedKeys.v02788, maskMove11), (EN.Certificate.SharedKeys.v02720, maskMove19), (EN.Certificate.SharedKeys.v02925, maskMove12), (EN.Certificate.SharedKeys.v03090, maskMove17), (EN.Certificate.SharedKeys.v03336, maskMove13)]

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
  replayPatternAt 3 ⟨185, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-3304253) 67108864, #[(⟨5, 185, 4, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 185, 4, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 760, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5911, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01956, maskMove21), (EN.Certificate.SharedKeys.v06030, maskMove22), (EN.Certificate.SharedKeys.v12288, maskMove23), (EN.Certificate.SharedKeys.v07219, maskMove24), (EN.Certificate.SharedKeys.v12337, maskMove25), (EN.Certificate.SharedKeys.v09511, maskMove26), (EN.Certificate.SharedKeys.v12518, maskMove27), (EN.Certificate.SharedKeys.v09803, maskMove28), (EN.Certificate.SharedKeys.v12588, maskMove29), (EN.Certificate.SharedKeys.v09578, maskMove30), (EN.Certificate.SharedKeys.v12568, maskMove31), (EN.Certificate.SharedKeys.v09950, maskMove32), (EN.Certificate.SharedKeys.v12712, maskMove33), (EN.Certificate.SharedKeys.v12751, maskMove34), (EN.Certificate.SharedKeys.v13005, maskMove35), (EN.Certificate.SharedKeys.v13060, maskMove36), (EN.Certificate.SharedKeys.v13364, maskMove37)]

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
  replayPatternAt 3 ⟨185, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1226603) 33554432, #[(⟨5, 185, 4, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 185, 4, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 663, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 926, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5873, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5911, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01965, maskMove21), (EN.Certificate.SharedKeys.v04784, maskMove38), (EN.Certificate.SharedKeys.v06163, maskMove39), (EN.Certificate.SharedKeys.v07099, maskMove40), (EN.Certificate.SharedKeys.v08804, maskMove41), (EN.Certificate.SharedKeys.v07158, maskMove42), (EN.Certificate.SharedKeys.v08867, maskMove43), (EN.Certificate.SharedKeys.v11983, maskMove44), (EN.Certificate.SharedKeys.v12102, maskMove45), (EN.Certificate.SharedKeys.v07219, maskMove24), (EN.Certificate.SharedKeys.v12337, maskMove25), (EN.Certificate.SharedKeys.v09803, maskMove28), (EN.Certificate.SharedKeys.v12588, maskMove29), (EN.Certificate.SharedKeys.v09950, maskMove32), (EN.Certificate.SharedKeys.v12712, maskMove33), (EN.Certificate.SharedKeys.v13060, maskMove36), (EN.Certificate.SharedKeys.v13364, maskMove37)]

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
  replayPatternAt 3 ⟨185, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (1080197) 67108864, #[(⟨5, 185, 4, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 185, 4, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 694, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1780, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5941, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01961, maskMove21), (EN.Certificate.SharedKeys.v05068, maskMove46), (EN.Certificate.SharedKeys.v06334, maskMove47), (EN.Certificate.SharedKeys.v07099, maskMove40), (EN.Certificate.SharedKeys.v08804, maskMove41), (EN.Certificate.SharedKeys.v08617, maskMove48), (EN.Certificate.SharedKeys.v09155, maskMove49), (EN.Certificate.SharedKeys.v11983, maskMove44), (EN.Certificate.SharedKeys.v12102, maskMove45), (EN.Certificate.SharedKeys.v09511, maskMove26), (EN.Certificate.SharedKeys.v12518, maskMove27), (EN.Certificate.SharedKeys.v09803, maskMove28), (EN.Certificate.SharedKeys.v12588, maskMove29), (EN.Certificate.SharedKeys.v12751, maskMove34), (EN.Certificate.SharedKeys.v13005, maskMove35), (EN.Certificate.SharedKeys.v13060, maskMove36), (EN.Certificate.SharedKeys.v13364, maskMove37)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨185, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (8119) 33554432, #[(⟨5, 185, 4, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 185, 4, 4, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 694, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1780, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5941, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01958, maskMove21), (EN.Certificate.SharedKeys.v05208, maskMove50), (EN.Certificate.SharedKeys.v06397, maskMove51), (EN.Certificate.SharedKeys.v07158, maskMove42), (EN.Certificate.SharedKeys.v08867, maskMove43), (EN.Certificate.SharedKeys.v08617, maskMove48), (EN.Certificate.SharedKeys.v09155, maskMove49), (EN.Certificate.SharedKeys.v11983, maskMove44), (EN.Certificate.SharedKeys.v12102, maskMove45), (EN.Certificate.SharedKeys.v09578, maskMove30), (EN.Certificate.SharedKeys.v12568, maskMove31), (EN.Certificate.SharedKeys.v09950, maskMove32), (EN.Certificate.SharedKeys.v12712, maskMove33), (EN.Certificate.SharedKeys.v12751, maskMove34), (EN.Certificate.SharedKeys.v13005, maskMove35), (EN.Certificate.SharedKeys.v13060, maskMove36), (EN.Certificate.SharedKeys.v13364, maskMove37)]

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
  replayPatternAt 3 ⟨185, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-1311119) 67108864, #[(⟨5, 185, 4, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 185, 4, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 633, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5907, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 761, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5911, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5941, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5941, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01970, maskMove21), (EN.Certificate.SharedKeys.v04539, maskMove52), (EN.Certificate.SharedKeys.v06163, maskMove39), (EN.Certificate.SharedKeys.v06334, maskMove47), (EN.Certificate.SharedKeys.v08804, maskMove41), (EN.Certificate.SharedKeys.v06397, maskMove51), (EN.Certificate.SharedKeys.v08867, maskMove43), (EN.Certificate.SharedKeys.v09155, maskMove49), (EN.Certificate.SharedKeys.v12102, maskMove45), (EN.Certificate.SharedKeys.v12288, maskMove23), (EN.Certificate.SharedKeys.v12337, maskMove25), (EN.Certificate.SharedKeys.v12518, maskMove27), (EN.Certificate.SharedKeys.v12588, maskMove29), (EN.Certificate.SharedKeys.v12568, maskMove31), (EN.Certificate.SharedKeys.v12712, maskMove33), (EN.Certificate.SharedKeys.v13005, maskMove35), (EN.Certificate.SharedKeys.v13364, maskMove37)]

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
  replayPatternAt 4 ⟨760, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-2189621) 67108864, #[(⟨6, 760, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2552, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42418, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06030, maskMove53), (EN.Certificate.SharedKeys.v16520, maskMove54), (EN.Certificate.SharedKeys.v17288, maskMove55), (EN.Certificate.SharedKeys.v18624, maskMove56), (EN.Certificate.SharedKeys.v19529, maskMove57), (EN.Certificate.SharedKeys.v18627, maskMove58), (EN.Certificate.SharedKeys.v19540, maskMove59), (EN.Certificate.SharedKeys.v22903, maskMove60), (EN.Certificate.SharedKeys.v23267, maskMove61), (EN.Certificate.SharedKeys.v22075, maskMove62), (EN.Certificate.SharedKeys.v24281, maskMove63), (EN.Certificate.SharedKeys.v25852, maskMove64), (EN.Certificate.SharedKeys.v26745, maskMove65), (EN.Certificate.SharedKeys.v25861, maskMove66), (EN.Certificate.SharedKeys.v26763, maskMove67), (EN.Certificate.SharedKeys.v30449, maskMove68), (EN.Certificate.SharedKeys.v30932, maskMove69), (EN.Certificate.SharedKeys.v25125, maskMove70), (EN.Certificate.SharedKeys.v25155, maskMove71), (EN.Certificate.SharedKeys.v28256, maskMove72), (EN.Certificate.SharedKeys.v28312, maskMove73), (EN.Certificate.SharedKeys.v28265, maskMove74), (EN.Certificate.SharedKeys.v28331, maskMove75), (EN.Certificate.SharedKeys.v31342, maskMove76), (EN.Certificate.SharedKeys.v31691, maskMove77), (EN.Certificate.SharedKeys.v32050, maskMove78), (EN.Certificate.SharedKeys.v32121, maskMove79), (EN.Certificate.SharedKeys.v32200, maskMove80), (EN.Certificate.SharedKeys.v32321, maskMove81), (EN.Certificate.SharedKeys.v32204, maskMove82), (EN.Certificate.SharedKeys.v32325, maskMove83), (EN.Certificate.SharedKeys.v32411, maskMove84), (EN.Certificate.SharedKeys.v32517, maskMove85)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨760, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (2797081) 33554432, #[(⟨6, 760, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39920, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06029, maskMove53), (EN.Certificate.SharedKeys.v16722, maskMove86), (EN.Certificate.SharedKeys.v17288, maskMove55), (EN.Certificate.SharedKeys.v19391, maskMove87), (EN.Certificate.SharedKeys.v19529, maskMove57), (EN.Certificate.SharedKeys.v19395, maskMove88), (EN.Certificate.SharedKeys.v19540, maskMove59), (EN.Certificate.SharedKeys.v23208, maskMove89), (EN.Certificate.SharedKeys.v23267, maskMove61), (EN.Certificate.SharedKeys.v24164, maskMove90), (EN.Certificate.SharedKeys.v24281, maskMove63), (EN.Certificate.SharedKeys.v26514, maskMove91), (EN.Certificate.SharedKeys.v26745, maskMove65), (EN.Certificate.SharedKeys.v26532, maskMove92), (EN.Certificate.SharedKeys.v26763, maskMove67), (EN.Certificate.SharedKeys.v30880, maskMove93), (EN.Certificate.SharedKeys.v30932, maskMove69), (EN.Certificate.SharedKeys.v24543, maskMove94), (EN.Certificate.SharedKeys.v25155, maskMove71), (EN.Certificate.SharedKeys.v27510, maskMove95), (EN.Certificate.SharedKeys.v28312, maskMove73), (EN.Certificate.SharedKeys.v27527, maskMove96), (EN.Certificate.SharedKeys.v28331, maskMove75), (EN.Certificate.SharedKeys.v31639, maskMove97), (EN.Certificate.SharedKeys.v31691, maskMove77), (EN.Certificate.SharedKeys.v32078, maskMove98), (EN.Certificate.SharedKeys.v32121, maskMove79), (EN.Certificate.SharedKeys.v32255, maskMove99), (EN.Certificate.SharedKeys.v32321, maskMove81), (EN.Certificate.SharedKeys.v32259, maskMove100), (EN.Certificate.SharedKeys.v32325, maskMove83), (EN.Certificate.SharedKeys.v32459, maskMove101), (EN.Certificate.SharedKeys.v32517, maskMove85)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex1 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨760, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-9073693) 67108864, #[(⟨6, 760, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6826, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39920, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06028, maskMove53), (EN.Certificate.SharedKeys.v17991, maskMove102), (EN.Certificate.SharedKeys.v18624, maskMove56), (EN.Certificate.SharedKeys.v19391, maskMove87), (EN.Certificate.SharedKeys.v19529, maskMove57), (EN.Certificate.SharedKeys.v22665, maskMove103), (EN.Certificate.SharedKeys.v22903, maskMove60), (EN.Certificate.SharedKeys.v23208, maskMove89), (EN.Certificate.SharedKeys.v23267, maskMove61), (EN.Certificate.SharedKeys.v24675, maskMove104), (EN.Certificate.SharedKeys.v25852, maskMove64), (EN.Certificate.SharedKeys.v26514, maskMove91), (EN.Certificate.SharedKeys.v26745, maskMove65), (EN.Certificate.SharedKeys.v30406, maskMove105), (EN.Certificate.SharedKeys.v30449, maskMove68), (EN.Certificate.SharedKeys.v30880, maskMove93), (EN.Certificate.SharedKeys.v30932, maskMove69), (EN.Certificate.SharedKeys.v27398, maskMove106), (EN.Certificate.SharedKeys.v28256, maskMove72), (EN.Certificate.SharedKeys.v27510, maskMove95), (EN.Certificate.SharedKeys.v28312, maskMove73), (EN.Certificate.SharedKeys.v31299, maskMove107), (EN.Certificate.SharedKeys.v31342, maskMove76), (EN.Certificate.SharedKeys.v31639, maskMove97), (EN.Certificate.SharedKeys.v31691, maskMove77), (EN.Certificate.SharedKeys.v32151, maskMove108), (EN.Certificate.SharedKeys.v32200, maskMove80), (EN.Certificate.SharedKeys.v32255, maskMove99), (EN.Certificate.SharedKeys.v32321, maskMove81), (EN.Certificate.SharedKeys.v32363, maskMove109), (EN.Certificate.SharedKeys.v32411, maskMove84), (EN.Certificate.SharedKeys.v32459, maskMove101), (EN.Certificate.SharedKeys.v32517, maskMove85)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex2 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨760, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (107761) 67108864, #[(⟨6, 760, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6826, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39920, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06027, maskMove53), (EN.Certificate.SharedKeys.v18018, maskMove110), (EN.Certificate.SharedKeys.v18627, maskMove58), (EN.Certificate.SharedKeys.v19395, maskMove88), (EN.Certificate.SharedKeys.v19540, maskMove59), (EN.Certificate.SharedKeys.v22665, maskMove103), (EN.Certificate.SharedKeys.v22903, maskMove60), (EN.Certificate.SharedKeys.v23208, maskMove89), (EN.Certificate.SharedKeys.v23267, maskMove61), (EN.Certificate.SharedKeys.v24710, maskMove111), (EN.Certificate.SharedKeys.v25861, maskMove66), (EN.Certificate.SharedKeys.v26532, maskMove92), (EN.Certificate.SharedKeys.v26763, maskMove67), (EN.Certificate.SharedKeys.v30406, maskMove105), (EN.Certificate.SharedKeys.v30449, maskMove68), (EN.Certificate.SharedKeys.v30880, maskMove93), (EN.Certificate.SharedKeys.v30932, maskMove69), (EN.Certificate.SharedKeys.v27410, maskMove112), (EN.Certificate.SharedKeys.v28265, maskMove74), (EN.Certificate.SharedKeys.v27527, maskMove96), (EN.Certificate.SharedKeys.v28331, maskMove75), (EN.Certificate.SharedKeys.v31299, maskMove107), (EN.Certificate.SharedKeys.v31342, maskMove76), (EN.Certificate.SharedKeys.v31639, maskMove97), (EN.Certificate.SharedKeys.v31691, maskMove77), (EN.Certificate.SharedKeys.v32153, maskMove113), (EN.Certificate.SharedKeys.v32204, maskMove82), (EN.Certificate.SharedKeys.v32259, maskMove100), (EN.Certificate.SharedKeys.v32325, maskMove83), (EN.Certificate.SharedKeys.v32363, maskMove109), (EN.Certificate.SharedKeys.v32411, maskMove84), (EN.Certificate.SharedKeys.v32459, maskMove101), (EN.Certificate.SharedKeys.v32517, maskMove85)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex3 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨760, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-2584123) 33554432, #[(⟨6, 760, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39459, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06026, maskMove53), (EN.Certificate.SharedKeys.v21639, maskMove114), (EN.Certificate.SharedKeys.v22075, maskMove62), (EN.Certificate.SharedKeys.v24164, maskMove90), (EN.Certificate.SharedKeys.v24281, maskMove63), (EN.Certificate.SharedKeys.v24675, maskMove104), (EN.Certificate.SharedKeys.v25852, maskMove64), (EN.Certificate.SharedKeys.v26514, maskMove91), (EN.Certificate.SharedKeys.v26745, maskMove65), (EN.Certificate.SharedKeys.v24710, maskMove111), (EN.Certificate.SharedKeys.v25861, maskMove66), (EN.Certificate.SharedKeys.v26532, maskMove92), (EN.Certificate.SharedKeys.v26763, maskMove67), (EN.Certificate.SharedKeys.v30406, maskMove105), (EN.Certificate.SharedKeys.v30449, maskMove68), (EN.Certificate.SharedKeys.v30880, maskMove93), (EN.Certificate.SharedKeys.v30932, maskMove69), (EN.Certificate.SharedKeys.v23497, maskMove115), (EN.Certificate.SharedKeys.v32050, maskMove78), (EN.Certificate.SharedKeys.v32078, maskMove98), (EN.Certificate.SharedKeys.v32121, maskMove79), (EN.Certificate.SharedKeys.v32151, maskMove108), (EN.Certificate.SharedKeys.v32200, maskMove80), (EN.Certificate.SharedKeys.v32255, maskMove99), (EN.Certificate.SharedKeys.v32321, maskMove81), (EN.Certificate.SharedKeys.v32153, maskMove113), (EN.Certificate.SharedKeys.v32204, maskMove82), (EN.Certificate.SharedKeys.v32259, maskMove100), (EN.Certificate.SharedKeys.v32325, maskMove83), (EN.Certificate.SharedKeys.v32363, maskMove109), (EN.Certificate.SharedKeys.v32411, maskMove84), (EN.Certificate.SharedKeys.v32459, maskMove101), (EN.Certificate.SharedKeys.v32517, maskMove85)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex4 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨760, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-2796577) 67108864, #[(⟨6, 760, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39536, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42418, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06025, maskMove53), (EN.Certificate.SharedKeys.v22046, maskMove116), (EN.Certificate.SharedKeys.v25125, maskMove70), (EN.Certificate.SharedKeys.v24543, maskMove94), (EN.Certificate.SharedKeys.v25155, maskMove71), (EN.Certificate.SharedKeys.v27398, maskMove106), (EN.Certificate.SharedKeys.v28256, maskMove72), (EN.Certificate.SharedKeys.v27510, maskMove95), (EN.Certificate.SharedKeys.v28312, maskMove73), (EN.Certificate.SharedKeys.v27410, maskMove112), (EN.Certificate.SharedKeys.v28265, maskMove74), (EN.Certificate.SharedKeys.v27527, maskMove96), (EN.Certificate.SharedKeys.v28331, maskMove75), (EN.Certificate.SharedKeys.v31299, maskMove107), (EN.Certificate.SharedKeys.v31342, maskMove76), (EN.Certificate.SharedKeys.v31639, maskMove97), (EN.Certificate.SharedKeys.v31691, maskMove77), (EN.Certificate.SharedKeys.v23497, maskMove115), (EN.Certificate.SharedKeys.v32050, maskMove78), (EN.Certificate.SharedKeys.v32078, maskMove98), (EN.Certificate.SharedKeys.v32121, maskMove79), (EN.Certificate.SharedKeys.v32151, maskMove108), (EN.Certificate.SharedKeys.v32200, maskMove80), (EN.Certificate.SharedKeys.v32255, maskMove99), (EN.Certificate.SharedKeys.v32321, maskMove81), (EN.Certificate.SharedKeys.v32153, maskMove113), (EN.Certificate.SharedKeys.v32204, maskMove82), (EN.Certificate.SharedKeys.v32259, maskMove100), (EN.Certificate.SharedKeys.v32325, maskMove83), (EN.Certificate.SharedKeys.v32363, maskMove109), (EN.Certificate.SharedKeys.v32411, maskMove84), (EN.Certificate.SharedKeys.v32459, maskMove101), (EN.Certificate.SharedKeys.v32517, maskMove85)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06720
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06736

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
  level := 1
  source := 7
  destination := 7
  witness := ⟨#[0, 2, 1], #[0, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 2
  source := 27
  destination := 15
  witness := ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 2
  source := 59
  destination := 31
  witness := ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 3
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 3
  source := 95
  destination := 63
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 3
  source := 287
  destination := 63
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 3
  source := 351
  destination := 191
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 3
  source := 543
  destination := 207
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 3
  source := 607
  destination := 223
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 3
  source := 799
  destination := 223
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 3
  source := 863
  destination := 255
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 3
  source := 87
  destination := 59
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 3
  source := 343
  destination := 187
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 3
  source := 599
  destination := 221
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 3
  source := 855
  destination := 254
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 3
  source := 535
  destination := 185
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 3
  source := 791
  destination := 221
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 3
  source := 185
  destination := 185
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 17001
  destination := 760
  witness := ⟨#[4, 1, 2, 3, 0, 5], #[4, 1, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 17017
  destination := 5907
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 17257
  destination := 926
  witness := ⟨#[4, 0, 2, 3, 1, 5], #[1, 4, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 17273
  destination := 5911
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 19049
  destination := 1881
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 19065
  destination := 5941
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 19305
  destination := 1885
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 4
  source := 19321
  destination := 5943
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 4
  source := 25193
  destination := 1881
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 4
  source := 25209
  destination := 5941
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 4
  source := 25449
  destination := 1885
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 4
  source := 25465
  destination := 5943
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 4
  source := 27241
  destination := 5948
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 4
  source := 27257
  destination := 5949
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 4
  source := 27497
  destination := 5950
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 4
  source := 27513
  destination := 5951
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 4
  source := 873
  destination := 663
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 4
  source := 889
  destination := 761
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 4
  source := 2921
  destination := 923
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 4
  source := 2937
  destination := 1781
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 4
  source := 9065
  destination := 923
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 4
  source := 9081
  destination := 1781
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 4
  source := 11113
  destination := 5873
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 4
  source := 11129
  destination := 5875
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 3
  source := 185
  destination := 185
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 4
  source := 2665
  destination := 694
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 4
  source := 2681
  destination := 762
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 4
  source := 10857
  destination := 1780
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 4
  source := 10873
  destination := 1788
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 4
  source := 633
  destination := 633
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 4
  source := 8825
  destination := 762
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 760
  destination := 760
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 2552
  destination := 2552
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 3576
  destination := 3064
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 18936
  destination := 6904
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 19960
  destination := 7156
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 133624
  destination := 6904
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 134648
  destination := 7156
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 150008
  destination := 39672
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 151032
  destination := 39922
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 526840
  destination := 39537
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 527864
  destination := 41964
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 543224
  destination := 43884
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 544248
  destination := 44012
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 657912
  destination := 43884
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 658936
  destination := 44012
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 674296
  destination := 48049
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 675320
  destination := 48113
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1051128
  destination := 42418
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1052152
  destination := 42422
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1067512
  destination := 44466
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1068536
  destination := 44470
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1182200
  destination := 44466
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1183224
  destination := 44470
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1198584
  destination := 48561
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1199608
  destination := 48625
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1575416
  destination := 48689
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 1576440
  destination := 48691
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 1591800
  destination := 48693
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 1592824
  destination := 48695
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 1706488
  destination := 48693
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1707512
  destination := 48695
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 1722872
  destination := 48701
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1723896
  destination := 48703
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 3544
  destination := 2862
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 19928
  destination := 7152
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 134616
  destination := 7152
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 151000
  destination := 39920
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 527832
  destination := 41954
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 544216
  destination := 44008
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 658904
  destination := 44008
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 675288
  destination := 48112
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 1052120
  destination := 42108
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 1068504
  destination := 44342
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 1183192
  destination := 44342
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 1199576
  destination := 48624
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 1576408
  destination := 48690
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 5
  source := 1592792
  destination := 48694
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 5
  source := 1707480
  destination := 48694
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 5
  source := 1723864
  destination := 48702
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 4
  source := 760
  destination := 760
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 5
  source := 18904
  destination := 6826
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 5
  source := 149976
  destination := 39664
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 5
  source := 543192
  destination := 42220
  witness := ⟨#[2, 3, 0, 4, 1, 5, 6], #[2, 4, 0, 1, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 5
  source := 674264
  destination := 48048
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 5
  source := 1067480
  destination := 44337
  witness := ⟨#[2, 0, 1, 6, 5, 3, 4], #[1, 2, 0, 5, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 5
  source := 1198552
  destination := 48560
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 5
  source := 1591768
  destination := 48692
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 5
  source := 1722840
  destination := 48700
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 2), #[1, 0, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-11029667) 67108864, #[(⟨3, 7, 0, 1, #[1, 0, 0]⟩, 1), (⟨3, 7, 0, 1, #[2, 0, 0]⟩, -1), (⟨4, 15, 0, 1, #[1, 0, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[1, 0, 0, 0]⟩, -2), (⟨4, 63, 0, 1, #[1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00106, maskMove0), (EN.Certificate.SharedKeys.v00317, maskMove1), (EN.Certificate.SharedKeys.v00560, maskMove2), (EN.Certificate.SharedKeys.v00560, maskMove3), (EN.Certificate.SharedKeys.v00706, maskMove4)]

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
  replayPatternAt 1 ⟨7, (0, 1), (0, 2), #[1, 0, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-5548107) 67108864, #[(⟨3, 7, 0, 1, #[1, 0, 0]⟩, 1), (⟨3, 7, 0, 1, #[1, 0, 1]⟩, -1), (⟨4, 15, 0, 3, #[0, 1, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[1, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 3, #[0, 0, 1, 0]⟩, -1), (⟨4, 63, 0, 1, #[1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00101, maskMove5), (EN.Certificate.SharedKeys.v00373, maskMove6), (EN.Certificate.SharedKeys.v00560, maskMove2), (EN.Certificate.SharedKeys.v00638, maskMove7), (EN.Certificate.SharedKeys.v00706, maskMove4)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-5548107) 67108864, #[(⟨3, 7, 0, 1, #[1, 0, 0]⟩, 1), (⟨3, 7, 0, 1, #[1, 0, 1]⟩, -1), (⟨4, 15, 0, 3, #[0, 1, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[1, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 3, #[0, 0, 1, 0]⟩, -1), (⟨4, 63, 0, 1, #[1, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 2), #[0, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (21955) 4194304, #[(⟨4, 15, 0, 1, #[0, 0, 0, 1]⟩, 1), (⟨4, 15, 0, 1, #[1, 0, 0, 1]⟩, -1), (⟨5, 31, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 63, 0, 1, #[0, 0, 0, 0, 1]⟩, -2), (⟨5, 191, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 207, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 3, #[0, 0, 0, 1, 0]⟩, -2), (⟨5, 255, 1, 2, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00318, maskMove1), (EN.Certificate.SharedKeys.v00893, maskMove8), (EN.Certificate.SharedKeys.v01463, maskMove9), (EN.Certificate.SharedKeys.v01463, maskMove10), (EN.Certificate.SharedKeys.v02293, maskMove11), (EN.Certificate.SharedKeys.v02452, maskMove12), (EN.Certificate.SharedKeys.v02843, maskMove13), (EN.Certificate.SharedKeys.v02843, maskMove14), (EN.Certificate.SharedKeys.v03357, maskMove15)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 2), #[0, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (392119) 67108864, #[(⟨4, 15, 0, 1, #[0, 0, 0, 1]⟩, 1), (⟨4, 15, 0, 1, #[0, 0, 1, 1]⟩, -1), (⟨5, 59, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 63, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 191, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 2, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00309, maskMove16), (EN.Certificate.SharedKeys.v01121, maskMove17), (EN.Certificate.SharedKeys.v01463, maskMove9), (EN.Certificate.SharedKeys.v02050, maskMove18), (EN.Certificate.SharedKeys.v02293, maskMove11), (EN.Certificate.SharedKeys.v02589, maskMove19), (EN.Certificate.SharedKeys.v02843, maskMove13), (EN.Certificate.SharedKeys.v03111, maskMove20), (EN.Certificate.SharedKeys.v03357, maskMove15)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (392119) 67108864, #[(⟨4, 15, 0, 1, #[0, 0, 0, 1]⟩, 1), (⟨4, 15, 0, 1, #[0, 0, 1, 1]⟩, -1), (⟨5, 59, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 63, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 191, 0, 1, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 2, #[0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 2), #[0, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-4197693) 33554432, #[(⟨4, 15, 0, 1, #[0, 0, 0, 1]⟩, 1), (⟨4, 15, 0, 1, #[0, 0, 0, 2]⟩, -1), (⟨5, 185, 4, 5, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 0, 3, #[0, 0, 0, 1, 0]⟩, -2), (⟨5, 223, 0, 3, #[0, 0, 0, 1, 0]⟩, -2), (⟨5, 254, 1, 2, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 2, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00306, maskMove1), (EN.Certificate.SharedKeys.v01986, maskMove21), (EN.Certificate.SharedKeys.v02452, maskMove12), (EN.Certificate.SharedKeys.v02589, maskMove19), (EN.Certificate.SharedKeys.v02843, maskMove13), (EN.Certificate.SharedKeys.v02589, maskMove22), (EN.Certificate.SharedKeys.v02843, maskMove14), (EN.Certificate.SharedKeys.v03111, maskMove20), (EN.Certificate.SharedKeys.v03357, maskMove15)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨185, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-2284495) 67108864, #[(⟨5, 185, 4, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 185, 4, 5, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 760, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1885, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 5948, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5911, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5943, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5949, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01977, maskMove23), (EN.Certificate.SharedKeys.v06036, maskMove24), (EN.Certificate.SharedKeys.v12300, maskMove25), (EN.Certificate.SharedKeys.v07224, maskMove26), (EN.Certificate.SharedKeys.v12350, maskMove27), (EN.Certificate.SharedKeys.v09524, maskMove28), (EN.Certificate.SharedKeys.v12530, maskMove29), (EN.Certificate.SharedKeys.v09824, maskMove30), (EN.Certificate.SharedKeys.v12609, maskMove31), (EN.Certificate.SharedKeys.v09524, maskMove32), (EN.Certificate.SharedKeys.v12530, maskMove33), (EN.Certificate.SharedKeys.v09824, maskMove34), (EN.Certificate.SharedKeys.v12609, maskMove35), (EN.Certificate.SharedKeys.v12757, maskMove36), (EN.Certificate.SharedKeys.v13012, maskMove37), (EN.Certificate.SharedKeys.v13066, maskMove38), (EN.Certificate.SharedKeys.v13371, maskMove39)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨185, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-579895) 33554432, #[(⟨5, 185, 4, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 185, 4, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 663, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 926, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1885, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 5873, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5911, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5943, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5875, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01983, maskMove23), (EN.Certificate.SharedKeys.v04791, maskMove40), (EN.Certificate.SharedKeys.v06170, maskMove41), (EN.Certificate.SharedKeys.v07112, maskMove42), (EN.Certificate.SharedKeys.v08818, maskMove43), (EN.Certificate.SharedKeys.v07112, maskMove44), (EN.Certificate.SharedKeys.v08818, maskMove45), (EN.Certificate.SharedKeys.v11989, maskMove46), (EN.Certificate.SharedKeys.v12109, maskMove47), (EN.Certificate.SharedKeys.v07224, maskMove26), (EN.Certificate.SharedKeys.v12350, maskMove27), (EN.Certificate.SharedKeys.v09824, maskMove30), (EN.Certificate.SharedKeys.v12609, maskMove31), (EN.Certificate.SharedKeys.v09824, maskMove34), (EN.Certificate.SharedKeys.v12609, maskMove35), (EN.Certificate.SharedKeys.v13066, maskMove38), (EN.Certificate.SharedKeys.v13371, maskMove39)]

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
  replayPatternAt 3 ⟨185, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (207111) 67108864, #[(⟨5, 185, 4, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 185, 4, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 694, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1780, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5941, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01979, maskMove48), (EN.Certificate.SharedKeys.v05103, maskMove49), (EN.Certificate.SharedKeys.v06355, maskMove50), (EN.Certificate.SharedKeys.v07112, maskMove42), (EN.Certificate.SharedKeys.v08818, maskMove43), (EN.Certificate.SharedKeys.v08631, maskMove51), (EN.Certificate.SharedKeys.v09168, maskMove52), (EN.Certificate.SharedKeys.v11989, maskMove46), (EN.Certificate.SharedKeys.v12109, maskMove47), (EN.Certificate.SharedKeys.v09524, maskMove28), (EN.Certificate.SharedKeys.v12530, maskMove29), (EN.Certificate.SharedKeys.v09824, maskMove30), (EN.Certificate.SharedKeys.v12609, maskMove31), (EN.Certificate.SharedKeys.v12757, maskMove36), (EN.Certificate.SharedKeys.v13012, maskMove37), (EN.Certificate.SharedKeys.v13066, maskMove38), (EN.Certificate.SharedKeys.v13371, maskMove39)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (207111) 67108864, #[(⟨5, 185, 4, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 185, 4, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 694, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1780, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5941, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨185, (1, 2), (1, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-534037) 16777216, #[(⟨5, 185, 4, 5, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 185, 4, 5, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 633, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5907, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 761, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5911, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5941, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1781, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5943, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1788, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 6, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01987, maskMove23), (EN.Certificate.SharedKeys.v04545, maskMove53), (EN.Certificate.SharedKeys.v06170, maskMove41), (EN.Certificate.SharedKeys.v06355, maskMove50), (EN.Certificate.SharedKeys.v08818, maskMove43), (EN.Certificate.SharedKeys.v06355, maskMove54), (EN.Certificate.SharedKeys.v08818, maskMove45), (EN.Certificate.SharedKeys.v09168, maskMove52), (EN.Certificate.SharedKeys.v12109, maskMove47), (EN.Certificate.SharedKeys.v12300, maskMove25), (EN.Certificate.SharedKeys.v12350, maskMove27), (EN.Certificate.SharedKeys.v12530, maskMove29), (EN.Certificate.SharedKeys.v12609, maskMove31), (EN.Certificate.SharedKeys.v12530, maskMove33), (EN.Certificate.SharedKeys.v12609, maskMove35), (EN.Certificate.SharedKeys.v13012, maskMove37), (EN.Certificate.SharedKeys.v13371, maskMove39)]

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
  replayPatternAt 4 ⟨760, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-13465045) 67108864, #[(⟨6, 760, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2552, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39672, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44012, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48049, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42418, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44470, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48561, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48701, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06036, maskMove55), (EN.Certificate.SharedKeys.v16521, maskMove56), (EN.Certificate.SharedKeys.v17289, maskMove57), (EN.Certificate.SharedKeys.v18625, maskMove58), (EN.Certificate.SharedKeys.v19531, maskMove59), (EN.Certificate.SharedKeys.v18625, maskMove60), (EN.Certificate.SharedKeys.v19531, maskMove61), (EN.Certificate.SharedKeys.v22904, maskMove62), (EN.Certificate.SharedKeys.v23268, maskMove63), (EN.Certificate.SharedKeys.v22076, maskMove64), (EN.Certificate.SharedKeys.v24283, maskMove65), (EN.Certificate.SharedKeys.v25854, maskMove66), (EN.Certificate.SharedKeys.v26748, maskMove67), (EN.Certificate.SharedKeys.v25854, maskMove68), (EN.Certificate.SharedKeys.v26748, maskMove69), (EN.Certificate.SharedKeys.v30450, maskMove70), (EN.Certificate.SharedKeys.v30933, maskMove71), (EN.Certificate.SharedKeys.v25126, maskMove72), (EN.Certificate.SharedKeys.v25157, maskMove73), (EN.Certificate.SharedKeys.v28257, maskMove74), (EN.Certificate.SharedKeys.v28314, maskMove75), (EN.Certificate.SharedKeys.v28257, maskMove76), (EN.Certificate.SharedKeys.v28314, maskMove77), (EN.Certificate.SharedKeys.v31343, maskMove78), (EN.Certificate.SharedKeys.v31692, maskMove79), (EN.Certificate.SharedKeys.v32051, maskMove80), (EN.Certificate.SharedKeys.v32122, maskMove81), (EN.Certificate.SharedKeys.v32201, maskMove82), (EN.Certificate.SharedKeys.v32322, maskMove83), (EN.Certificate.SharedKeys.v32201, maskMove84), (EN.Certificate.SharedKeys.v32322, maskMove85), (EN.Certificate.SharedKeys.v32412, maskMove86), (EN.Certificate.SharedKeys.v32518, maskMove87)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨760, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-14203939) 67108864, #[(⟨6, 760, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39920, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44012, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48112, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44470, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48624, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48702, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06035, maskMove55), (EN.Certificate.SharedKeys.v16723, maskMove88), (EN.Certificate.SharedKeys.v17289, maskMove57), (EN.Certificate.SharedKeys.v19392, maskMove89), (EN.Certificate.SharedKeys.v19531, maskMove59), (EN.Certificate.SharedKeys.v19392, maskMove90), (EN.Certificate.SharedKeys.v19531, maskMove61), (EN.Certificate.SharedKeys.v23209, maskMove91), (EN.Certificate.SharedKeys.v23268, maskMove63), (EN.Certificate.SharedKeys.v24165, maskMove92), (EN.Certificate.SharedKeys.v24283, maskMove65), (EN.Certificate.SharedKeys.v26517, maskMove93), (EN.Certificate.SharedKeys.v26748, maskMove67), (EN.Certificate.SharedKeys.v26517, maskMove94), (EN.Certificate.SharedKeys.v26748, maskMove69), (EN.Certificate.SharedKeys.v30881, maskMove95), (EN.Certificate.SharedKeys.v30933, maskMove71), (EN.Certificate.SharedKeys.v24544, maskMove96), (EN.Certificate.SharedKeys.v25157, maskMove73), (EN.Certificate.SharedKeys.v27512, maskMove97), (EN.Certificate.SharedKeys.v28314, maskMove75), (EN.Certificate.SharedKeys.v27512, maskMove98), (EN.Certificate.SharedKeys.v28314, maskMove77), (EN.Certificate.SharedKeys.v31640, maskMove99), (EN.Certificate.SharedKeys.v31692, maskMove79), (EN.Certificate.SharedKeys.v32079, maskMove100), (EN.Certificate.SharedKeys.v32122, maskMove81), (EN.Certificate.SharedKeys.v32256, maskMove101), (EN.Certificate.SharedKeys.v32322, maskMove83), (EN.Certificate.SharedKeys.v32256, maskMove102), (EN.Certificate.SharedKeys.v32322, maskMove85), (EN.Certificate.SharedKeys.v32460, maskMove103), (EN.Certificate.SharedKeys.v32518, maskMove87)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨760, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-1596775) 33554432, #[(⟨6, 760, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6826, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39920, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06034, maskMove104), (EN.Certificate.SharedKeys.v17997, maskMove105), (EN.Certificate.SharedKeys.v18625, maskMove58), (EN.Certificate.SharedKeys.v19392, maskMove89), (EN.Certificate.SharedKeys.v19531, maskMove59), (EN.Certificate.SharedKeys.v22666, maskMove106), (EN.Certificate.SharedKeys.v22904, maskMove62), (EN.Certificate.SharedKeys.v23209, maskMove91), (EN.Certificate.SharedKeys.v23268, maskMove63), (EN.Certificate.SharedKeys.v24682, maskMove107), (EN.Certificate.SharedKeys.v25854, maskMove66), (EN.Certificate.SharedKeys.v26517, maskMove93), (EN.Certificate.SharedKeys.v26748, maskMove67), (EN.Certificate.SharedKeys.v30407, maskMove108), (EN.Certificate.SharedKeys.v30450, maskMove70), (EN.Certificate.SharedKeys.v30881, maskMove95), (EN.Certificate.SharedKeys.v30933, maskMove71), (EN.Certificate.SharedKeys.v27400, maskMove109), (EN.Certificate.SharedKeys.v28257, maskMove74), (EN.Certificate.SharedKeys.v27512, maskMove97), (EN.Certificate.SharedKeys.v28314, maskMove75), (EN.Certificate.SharedKeys.v31300, maskMove110), (EN.Certificate.SharedKeys.v31343, maskMove78), (EN.Certificate.SharedKeys.v31640, maskMove99), (EN.Certificate.SharedKeys.v31692, maskMove79), (EN.Certificate.SharedKeys.v32152, maskMove111), (EN.Certificate.SharedKeys.v32201, maskMove82), (EN.Certificate.SharedKeys.v32256, maskMove101), (EN.Certificate.SharedKeys.v32322, maskMove83), (EN.Certificate.SharedKeys.v32364, maskMove112), (EN.Certificate.SharedKeys.v32412, maskMove86), (EN.Certificate.SharedKeys.v32460, maskMove103), (EN.Certificate.SharedKeys.v32518, maskMove87)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-1596775) 33554432, #[(⟨6, 760, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6826, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39920, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  rowOK14 H w D hD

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

end EN.Certificate.ReplayDegreeRows.Rows06736
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06752

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 4
  source := 760
  destination := 760
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 5
  source := 526808
  destination := 39459
  witness := ⟨#[1, 2, 3, 4, 0, 5, 6], #[4, 0, 1, 2, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 526840
  destination := 39537
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 527832
  destination := 41954
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 527864
  destination := 41964
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 543192
  destination := 42220
  witness := ⟨#[2, 3, 0, 4, 1, 5, 6], #[2, 4, 0, 1, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 543224
  destination := 43884
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 544216
  destination := 44008
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 544248
  destination := 44012
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 657880
  destination := 42220
  witness := ⟨#[2, 3, 4, 0, 1, 5, 6], #[3, 4, 0, 1, 2, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 657912
  destination := 43884
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 658904
  destination := 44008
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 658936
  destination := 44012
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 674264
  destination := 48048
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 674296
  destination := 48049
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 675288
  destination := 48112
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 675320
  destination := 48113
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1575384
  destination := 40498
  witness := ⟨#[5, 2, 3, 4, 0, 1, 6], #[4, 5, 1, 2, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1575416
  destination := 48689
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1576408
  destination := 48690
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1576440
  destination := 48691
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1591768
  destination := 48692
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1591800
  destination := 48693
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1592792
  destination := 48694
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1592824
  destination := 48695
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1706456
  destination := 48692
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1706488
  destination := 48693
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1707480
  destination := 48694
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1707512
  destination := 48695
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1722840
  destination := 48700
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1722872
  destination := 48701
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1723864
  destination := 48702
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1723896
  destination := 48703
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 1051096
  destination := 39536
  witness := ⟨#[5, 2, 3, 4, 1, 0, 6], #[5, 4, 1, 2, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 1051128
  destination := 42418
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 1052120
  destination := 42108
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 1052152
  destination := 42422
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 1067480
  destination := 44337
  witness := ⟨#[2, 0, 1, 6, 5, 3, 4], #[1, 2, 0, 5, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 1067512
  destination := 44466
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 1068504
  destination := 44342
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 1068536
  destination := 44470
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1182168
  destination := 44337
  witness := ⟨#[2, 0, 6, 1, 5, 3, 4], #[1, 3, 0, 5, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1182200
  destination := 44466
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1183192
  destination := 44342
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1183224
  destination := 44470
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1198552
  destination := 48560
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1198584
  destination := 48561
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1199576
  destination := 48624
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1199608
  destination := 48625
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 3
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 3
  source := 95
  destination := 63
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 3
  source := 287
  destination := 63
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 3
  source := 351
  destination := 191
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 3
  source := 543
  destination := 207
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 3
  source := 607
  destination := 223
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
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
  source := 863
  destination := 255
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 3
  source := 87
  destination := 59
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 3
  source := 343
  destination := 187
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 3
  source := 599
  destination := 221
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 3
  source := 855
  destination := 254
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 3
  source := 279
  destination := 59
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 3
  source := 791
  destination := 221
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 3
  source := 535
  destination := 185
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 3
  source := 185
  destination := 185
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 17001
  destination := 760
  witness := ⟨#[4, 1, 2, 3, 0, 5], #[4, 1, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 17017
  destination := 5907
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 17257
  destination := 926
  witness := ⟨#[4, 0, 2, 3, 1, 5], #[1, 4, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 17273
  destination := 5911
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 19049
  destination := 1881
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 19065
  destination := 5941
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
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
  source := 25193
  destination := 1881
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 25209
  destination := 5941
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 25449
  destination := 1885
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 25465
  destination := 5943
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 27241
  destination := 5948
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 27257
  destination := 5949
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 27497
  destination := 5950
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 27513
  destination := 5951
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 873
  destination := 663
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 889
  destination := 761
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 2921
  destination := 923
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 2937
  destination := 1781
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 9065
  destination := 923
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 9081
  destination := 1781
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 11113
  destination := 5873
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 11129
  destination := 5875
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 2665
  destination := 694
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 2681
  destination := 762
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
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
  source := 8809
  destination := 694
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 8825
  destination := 762
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 633
  destination := 633
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 2552
  destination := 2552
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 3576
  destination := 3064
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 18936
  destination := 6904
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 19960
  destination := 7156
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 5
  source := 133624
  destination := 6904
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 5
  source := 134648
  destination := 7156
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 5
  source := 150008
  destination := 39672
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 5
  source := 151032
  destination := 39922
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 5
  source := 3544
  destination := 2862
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 5
  source := 19928
  destination := 7152
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 5
  source := 134616
  destination := 7152
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 5
  source := 151000
  destination := 39920
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 5
  source := 1052120
  destination := 42108
  witness := ⟨#[2, 0, 3, 4, 5, 1, 6], #[1, 5, 0, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 5
  source := 1576408
  destination := 48690
  witness := ⟨#[6, 2, 3, 4, 0, 1, 5], #[4, 5, 1, 2, 3, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 5
  source := 18904
  destination := 6826
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 5
  source := 149976
  destination := 39664
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 5
  source := 1591768
  destination := 48692
  witness := ⟨#[6, 3, 2, 4, 0, 1, 5], #[4, 5, 2, 1, 3, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 5
  source := 133592
  destination := 6826
  witness := ⟨#[1, 2, 4, 0, 3, 5, 6], #[3, 0, 1, 4, 2, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove115 : CheckedMaskMove where
  level := 5
  source := 1706456
  destination := 48692
  witness := ⟨#[6, 3, 4, 2, 0, 1, 5], #[4, 5, 3, 1, 2, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨760, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-1283369) 67108864, #[(⟨6, 760, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 5, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39459, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43884, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44008, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44012, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48048, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48693, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48694, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48700, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06033, maskMove0), (EN.Certificate.SharedKeys.v21640, maskMove1), (EN.Certificate.SharedKeys.v22076, maskMove2), (EN.Certificate.SharedKeys.v24165, maskMove3), (EN.Certificate.SharedKeys.v24283, maskMove4), (EN.Certificate.SharedKeys.v24682, maskMove5), (EN.Certificate.SharedKeys.v25854, maskMove6), (EN.Certificate.SharedKeys.v26517, maskMove7), (EN.Certificate.SharedKeys.v26748, maskMove8), (EN.Certificate.SharedKeys.v24682, maskMove9), (EN.Certificate.SharedKeys.v25854, maskMove10), (EN.Certificate.SharedKeys.v26517, maskMove11), (EN.Certificate.SharedKeys.v26748, maskMove12), (EN.Certificate.SharedKeys.v30407, maskMove13), (EN.Certificate.SharedKeys.v30450, maskMove14), (EN.Certificate.SharedKeys.v30881, maskMove15), (EN.Certificate.SharedKeys.v30933, maskMove16), (EN.Certificate.SharedKeys.v23498, maskMove17), (EN.Certificate.SharedKeys.v32051, maskMove18), (EN.Certificate.SharedKeys.v32079, maskMove19), (EN.Certificate.SharedKeys.v32122, maskMove20), (EN.Certificate.SharedKeys.v32152, maskMove21), (EN.Certificate.SharedKeys.v32201, maskMove22), (EN.Certificate.SharedKeys.v32256, maskMove23), (EN.Certificate.SharedKeys.v32322, maskMove24), (EN.Certificate.SharedKeys.v32152, maskMove25), (EN.Certificate.SharedKeys.v32201, maskMove26), (EN.Certificate.SharedKeys.v32256, maskMove27), (EN.Certificate.SharedKeys.v32322, maskMove28), (EN.Certificate.SharedKeys.v32364, maskMove29), (EN.Certificate.SharedKeys.v32412, maskMove30), (EN.Certificate.SharedKeys.v32460, maskMove31), (EN.Certificate.SharedKeys.v32518, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex4 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨760, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-14055167) 67108864, #[(⟨6, 760, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39536, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42418, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44466, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44342, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44470, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48560, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48693, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48694, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48700, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06032, maskMove0), (EN.Certificate.SharedKeys.v22047, maskMove33), (EN.Certificate.SharedKeys.v25126, maskMove34), (EN.Certificate.SharedKeys.v24544, maskMove35), (EN.Certificate.SharedKeys.v25157, maskMove36), (EN.Certificate.SharedKeys.v27400, maskMove37), (EN.Certificate.SharedKeys.v28257, maskMove38), (EN.Certificate.SharedKeys.v27512, maskMove39), (EN.Certificate.SharedKeys.v28314, maskMove40), (EN.Certificate.SharedKeys.v27400, maskMove41), (EN.Certificate.SharedKeys.v28257, maskMove42), (EN.Certificate.SharedKeys.v27512, maskMove43), (EN.Certificate.SharedKeys.v28314, maskMove44), (EN.Certificate.SharedKeys.v31300, maskMove45), (EN.Certificate.SharedKeys.v31343, maskMove46), (EN.Certificate.SharedKeys.v31640, maskMove47), (EN.Certificate.SharedKeys.v31692, maskMove48), (EN.Certificate.SharedKeys.v23498, maskMove17), (EN.Certificate.SharedKeys.v32051, maskMove18), (EN.Certificate.SharedKeys.v32079, maskMove19), (EN.Certificate.SharedKeys.v32122, maskMove20), (EN.Certificate.SharedKeys.v32152, maskMove21), (EN.Certificate.SharedKeys.v32201, maskMove22), (EN.Certificate.SharedKeys.v32256, maskMove23), (EN.Certificate.SharedKeys.v32322, maskMove24), (EN.Certificate.SharedKeys.v32152, maskMove25), (EN.Certificate.SharedKeys.v32201, maskMove26), (EN.Certificate.SharedKeys.v32256, maskMove27), (EN.Certificate.SharedKeys.v32322, maskMove28), (EN.Certificate.SharedKeys.v32364, maskMove29), (EN.Certificate.SharedKeys.v32412, maskMove30), (EN.Certificate.SharedKeys.v32460, maskMove31), (EN.Certificate.SharedKeys.v32518, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex5 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 3), #[0, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-487107) 16777216, #[(⟨4, 15, 0, 2, #[0, 0, 0, 1]⟩, 1), (⟨4, 15, 0, 2, #[1, 0, 0, 1]⟩, -1), (⟨5, 31, 0, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 191, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 207, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 2, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00349, maskMove49), (EN.Certificate.SharedKeys.v00907, maskMove50), (EN.Certificate.SharedKeys.v01484, maskMove51), (EN.Certificate.SharedKeys.v01558, maskMove52), (EN.Certificate.SharedKeys.v02309, maskMove53), (EN.Certificate.SharedKeys.v02440, maskMove54), (EN.Certificate.SharedKeys.v02822, maskMove55), (EN.Certificate.SharedKeys.v02946, maskMove56), (EN.Certificate.SharedKeys.v03373, maskMove57)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 3), #[0, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-529029) 16777216, #[(⟨4, 15, 0, 2, #[0, 0, 0, 1]⟩, 1), (⟨4, 15, 0, 2, #[0, 1, 0, 1]⟩, -1), (⟨5, 59, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 63, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 191, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 0, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00339, maskMove49), (EN.Certificate.SharedKeys.v01142, maskMove58), (EN.Certificate.SharedKeys.v01484, maskMove51), (EN.Certificate.SharedKeys.v02066, maskMove59), (EN.Certificate.SharedKeys.v02309, maskMove53), (EN.Certificate.SharedKeys.v02568, maskMove60), (EN.Certificate.SharedKeys.v02822, maskMove55), (EN.Certificate.SharedKeys.v03127, maskMove61), (EN.Certificate.SharedKeys.v03373, maskMove57)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 3), #[0, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-2122719) 33554432, #[(⟨4, 15, 0, 2, #[0, 0, 0, 1]⟩, 1), (⟨4, 15, 0, 2, #[0, 0, 1, 1]⟩, -1), (⟨5, 59, 1, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 191, 0, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 2, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00333, maskMove49), (EN.Certificate.SharedKeys.v01184, maskMove62), (EN.Certificate.SharedKeys.v01558, maskMove52), (EN.Certificate.SharedKeys.v02066, maskMove59), (EN.Certificate.SharedKeys.v02309, maskMove53), (EN.Certificate.SharedKeys.v02644, maskMove63), (EN.Certificate.SharedKeys.v02946, maskMove56), (EN.Certificate.SharedKeys.v03127, maskMove61), (EN.Certificate.SharedKeys.v03373, maskMove57)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 3), #[0, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-310227) 67108864, #[(⟨4, 15, 0, 2, #[0, 0, 0, 1]⟩, 1), (⟨4, 15, 0, 2, #[0, 0, 0, 2]⟩, -1), (⟨5, 185, 0, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 3, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 2, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00330, maskMove49), (EN.Certificate.SharedKeys.v01879, maskMove64), (EN.Certificate.SharedKeys.v02440, maskMove54), (EN.Certificate.SharedKeys.v02568, maskMove60), (EN.Certificate.SharedKeys.v02822, maskMove55), (EN.Certificate.SharedKeys.v02644, maskMove63), (EN.Certificate.SharedKeys.v02946, maskMove56), (EN.Certificate.SharedKeys.v03127, maskMove61), (EN.Certificate.SharedKeys.v03373, maskMove57)]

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
  replayPatternAt 3 ⟨185, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (190879) 67108864, #[(⟨5, 185, 0, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 185, 0, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 760, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5911, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01866, maskMove65), (EN.Certificate.SharedKeys.v06043, maskMove66), (EN.Certificate.SharedKeys.v12294, maskMove67), (EN.Certificate.SharedKeys.v07231, maskMove68), (EN.Certificate.SharedKeys.v12343, maskMove69), (EN.Certificate.SharedKeys.v09517, maskMove70), (EN.Certificate.SharedKeys.v12523, maskMove71), (EN.Certificate.SharedKeys.v09817, maskMove72), (EN.Certificate.SharedKeys.v12602, maskMove73), (EN.Certificate.SharedKeys.v09545, maskMove74), (EN.Certificate.SharedKeys.v12551, maskMove75), (EN.Certificate.SharedKeys.v09915, maskMove76), (EN.Certificate.SharedKeys.v12680, maskMove77), (EN.Certificate.SharedKeys.v12764, maskMove78), (EN.Certificate.SharedKeys.v12973, maskMove79), (EN.Certificate.SharedKeys.v13073, maskMove80), (EN.Certificate.SharedKeys.v13332, maskMove81)]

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
  replayPatternAt 3 ⟨185, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-4795829) 67108864, #[(⟨5, 185, 0, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 185, 0, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 663, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 926, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5873, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5911, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01875, maskMove65), (EN.Certificate.SharedKeys.v04759, maskMove82), (EN.Certificate.SharedKeys.v06088, maskMove83), (EN.Certificate.SharedKeys.v07105, maskMove84), (EN.Certificate.SharedKeys.v08678, maskMove85), (EN.Certificate.SharedKeys.v07138, maskMove86), (EN.Certificate.SharedKeys.v08692, maskMove87), (EN.Certificate.SharedKeys.v11954, maskMove88), (EN.Certificate.SharedKeys.v12043, maskMove89), (EN.Certificate.SharedKeys.v07231, maskMove68), (EN.Certificate.SharedKeys.v12343, maskMove69), (EN.Certificate.SharedKeys.v09817, maskMove72), (EN.Certificate.SharedKeys.v12602, maskMove73), (EN.Certificate.SharedKeys.v09915, maskMove76), (EN.Certificate.SharedKeys.v12680, maskMove77), (EN.Certificate.SharedKeys.v13073, maskMove80), (EN.Certificate.SharedKeys.v13332, maskMove81)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-677319) 67108864, #[(⟨5, 185, 0, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 185, 0, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 694, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5941, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01871, maskMove65), (EN.Certificate.SharedKeys.v05089, maskMove90), (EN.Certificate.SharedKeys.v06229, maskMove91), (EN.Certificate.SharedKeys.v07105, maskMove84), (EN.Certificate.SharedKeys.v08678, maskMove85), (EN.Certificate.SharedKeys.v08557, maskMove92), (EN.Certificate.SharedKeys.v09112, maskMove93), (EN.Certificate.SharedKeys.v11954, maskMove88), (EN.Certificate.SharedKeys.v12043, maskMove89), (EN.Certificate.SharedKeys.v09517, maskMove70), (EN.Certificate.SharedKeys.v12523, maskMove71), (EN.Certificate.SharedKeys.v09817, maskMove72), (EN.Certificate.SharedKeys.v12602, maskMove73), (EN.Certificate.SharedKeys.v12764, maskMove78), (EN.Certificate.SharedKeys.v12973, maskMove79), (EN.Certificate.SharedKeys.v13073, maskMove80), (EN.Certificate.SharedKeys.v13332, maskMove81)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-914043) 33554432, #[(⟨5, 185, 0, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 185, 0, 4, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 694, 5, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5941, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01868, maskMove65), (EN.Certificate.SharedKeys.v05187, maskMove94), (EN.Certificate.SharedKeys.v06250, maskMove95), (EN.Certificate.SharedKeys.v07138, maskMove86), (EN.Certificate.SharedKeys.v08692, maskMove87), (EN.Certificate.SharedKeys.v08557, maskMove92), (EN.Certificate.SharedKeys.v09112, maskMove93), (EN.Certificate.SharedKeys.v11954, maskMove88), (EN.Certificate.SharedKeys.v12043, maskMove89), (EN.Certificate.SharedKeys.v09545, maskMove74), (EN.Certificate.SharedKeys.v12551, maskMove75), (EN.Certificate.SharedKeys.v09915, maskMove76), (EN.Certificate.SharedKeys.v12680, maskMove77), (EN.Certificate.SharedKeys.v12764, maskMove78), (EN.Certificate.SharedKeys.v12973, maskMove79), (EN.Certificate.SharedKeys.v13073, maskMove80), (EN.Certificate.SharedKeys.v13332, maskMove81)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (38169) 8388608, #[(⟨5, 185, 0, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 185, 0, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 633, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5907, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 761, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5911, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5941, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5941, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01880, maskMove65), (EN.Certificate.SharedKeys.v04504, maskMove96), (EN.Certificate.SharedKeys.v06088, maskMove83), (EN.Certificate.SharedKeys.v06229, maskMove91), (EN.Certificate.SharedKeys.v08678, maskMove85), (EN.Certificate.SharedKeys.v06250, maskMove95), (EN.Certificate.SharedKeys.v08692, maskMove87), (EN.Certificate.SharedKeys.v09112, maskMove93), (EN.Certificate.SharedKeys.v12043, maskMove89), (EN.Certificate.SharedKeys.v12294, maskMove67), (EN.Certificate.SharedKeys.v12343, maskMove69), (EN.Certificate.SharedKeys.v12523, maskMove71), (EN.Certificate.SharedKeys.v12602, maskMove73), (EN.Certificate.SharedKeys.v12551, maskMove75), (EN.Certificate.SharedKeys.v12680, maskMove77), (EN.Certificate.SharedKeys.v12973, maskMove79), (EN.Certificate.SharedKeys.v13332, maskMove81)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨760, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-18531) 524288, #[(⟨6, 760, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2552, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42418, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06043, maskMove0), (EN.Certificate.SharedKeys.v16522, maskMove97), (EN.Certificate.SharedKeys.v17290, maskMove98), (EN.Certificate.SharedKeys.v18626, maskMove99), (EN.Certificate.SharedKeys.v19532, maskMove100), (EN.Certificate.SharedKeys.v18628, maskMove101), (EN.Certificate.SharedKeys.v19541, maskMove102), (EN.Certificate.SharedKeys.v22905, maskMove103), (EN.Certificate.SharedKeys.v23269, maskMove104), (EN.Certificate.SharedKeys.v22070, maskMove2), (EN.Certificate.SharedKeys.v24282, maskMove4), (EN.Certificate.SharedKeys.v25853, maskMove6), (EN.Certificate.SharedKeys.v26747, maskMove8), (EN.Certificate.SharedKeys.v25857, maskMove10), (EN.Certificate.SharedKeys.v26759, maskMove12), (EN.Certificate.SharedKeys.v30451, maskMove14), (EN.Certificate.SharedKeys.v30934, maskMove16), (EN.Certificate.SharedKeys.v25127, maskMove34), (EN.Certificate.SharedKeys.v25158, maskMove36), (EN.Certificate.SharedKeys.v28258, maskMove38), (EN.Certificate.SharedKeys.v28315, maskMove40), (EN.Certificate.SharedKeys.v28266, maskMove42), (EN.Certificate.SharedKeys.v28332, maskMove44), (EN.Certificate.SharedKeys.v31344, maskMove46), (EN.Certificate.SharedKeys.v31693, maskMove48), (EN.Certificate.SharedKeys.v32052, maskMove18), (EN.Certificate.SharedKeys.v32123, maskMove20), (EN.Certificate.SharedKeys.v32202, maskMove22), (EN.Certificate.SharedKeys.v32323, maskMove24), (EN.Certificate.SharedKeys.v32205, maskMove26), (EN.Certificate.SharedKeys.v32326, maskMove28), (EN.Certificate.SharedKeys.v32413, maskMove30), (EN.Certificate.SharedKeys.v32519, maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨760, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-2187359) 33554432, #[(⟨6, 760, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39920, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06042, maskMove0), (EN.Certificate.SharedKeys.v16724, maskMove105), (EN.Certificate.SharedKeys.v17290, maskMove98), (EN.Certificate.SharedKeys.v19393, maskMove106), (EN.Certificate.SharedKeys.v19532, maskMove100), (EN.Certificate.SharedKeys.v19397, maskMove107), (EN.Certificate.SharedKeys.v19541, maskMove102), (EN.Certificate.SharedKeys.v23210, maskMove108), (EN.Certificate.SharedKeys.v23269, maskMove104), (EN.Certificate.SharedKeys.v24160, maskMove3), (EN.Certificate.SharedKeys.v24282, maskMove4), (EN.Certificate.SharedKeys.v26516, maskMove7), (EN.Certificate.SharedKeys.v26747, maskMove8), (EN.Certificate.SharedKeys.v26528, maskMove11), (EN.Certificate.SharedKeys.v26759, maskMove12), (EN.Certificate.SharedKeys.v30882, maskMove15), (EN.Certificate.SharedKeys.v30934, maskMove16), (EN.Certificate.SharedKeys.v24545, maskMove109), (EN.Certificate.SharedKeys.v25158, maskMove36), (EN.Certificate.SharedKeys.v27513, maskMove39), (EN.Certificate.SharedKeys.v28315, maskMove40), (EN.Certificate.SharedKeys.v27528, maskMove43), (EN.Certificate.SharedKeys.v28332, maskMove44), (EN.Certificate.SharedKeys.v31641, maskMove47), (EN.Certificate.SharedKeys.v31693, maskMove48), (EN.Certificate.SharedKeys.v32062, maskMove110), (EN.Certificate.SharedKeys.v32123, maskMove20), (EN.Certificate.SharedKeys.v32257, maskMove23), (EN.Certificate.SharedKeys.v32323, maskMove24), (EN.Certificate.SharedKeys.v32260, maskMove27), (EN.Certificate.SharedKeys.v32326, maskMove28), (EN.Certificate.SharedKeys.v32461, maskMove31), (EN.Certificate.SharedKeys.v32519, maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex1 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨760, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-3047421) 67108864, #[(⟨6, 760, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6826, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39920, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06041, maskMove0), (EN.Certificate.SharedKeys.v17996, maskMove111), (EN.Certificate.SharedKeys.v18626, maskMove99), (EN.Certificate.SharedKeys.v19393, maskMove106), (EN.Certificate.SharedKeys.v19532, maskMove100), (EN.Certificate.SharedKeys.v22667, maskMove112), (EN.Certificate.SharedKeys.v22905, maskMove103), (EN.Certificate.SharedKeys.v23210, maskMove108), (EN.Certificate.SharedKeys.v23269, maskMove104), (EN.Certificate.SharedKeys.v24679, maskMove5), (EN.Certificate.SharedKeys.v25853, maskMove6), (EN.Certificate.SharedKeys.v26516, maskMove7), (EN.Certificate.SharedKeys.v26747, maskMove8), (EN.Certificate.SharedKeys.v30408, maskMove13), (EN.Certificate.SharedKeys.v30451, maskMove14), (EN.Certificate.SharedKeys.v30882, maskMove15), (EN.Certificate.SharedKeys.v30934, maskMove16), (EN.Certificate.SharedKeys.v27399, maskMove37), (EN.Certificate.SharedKeys.v28258, maskMove38), (EN.Certificate.SharedKeys.v27513, maskMove39), (EN.Certificate.SharedKeys.v28315, maskMove40), (EN.Certificate.SharedKeys.v31301, maskMove45), (EN.Certificate.SharedKeys.v31344, maskMove46), (EN.Certificate.SharedKeys.v31641, maskMove47), (EN.Certificate.SharedKeys.v31693, maskMove48), (EN.Certificate.SharedKeys.v32133, maskMove113), (EN.Certificate.SharedKeys.v32202, maskMove22), (EN.Certificate.SharedKeys.v32257, maskMove23), (EN.Certificate.SharedKeys.v32323, maskMove24), (EN.Certificate.SharedKeys.v32365, maskMove29), (EN.Certificate.SharedKeys.v32413, maskMove30), (EN.Certificate.SharedKeys.v32461, maskMove31), (EN.Certificate.SharedKeys.v32519, maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex2 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨760, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (501529) 33554432, #[(⟨6, 760, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 5, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6826, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39920, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06040, maskMove0), (EN.Certificate.SharedKeys.v18017, maskMove114), (EN.Certificate.SharedKeys.v18628, maskMove101), (EN.Certificate.SharedKeys.v19397, maskMove107), (EN.Certificate.SharedKeys.v19541, maskMove102), (EN.Certificate.SharedKeys.v22667, maskMove112), (EN.Certificate.SharedKeys.v22905, maskMove103), (EN.Certificate.SharedKeys.v23210, maskMove108), (EN.Certificate.SharedKeys.v23269, maskMove104), (EN.Certificate.SharedKeys.v24704, maskMove9), (EN.Certificate.SharedKeys.v25857, maskMove10), (EN.Certificate.SharedKeys.v26528, maskMove11), (EN.Certificate.SharedKeys.v26759, maskMove12), (EN.Certificate.SharedKeys.v30408, maskMove13), (EN.Certificate.SharedKeys.v30451, maskMove14), (EN.Certificate.SharedKeys.v30882, maskMove15), (EN.Certificate.SharedKeys.v30934, maskMove16), (EN.Certificate.SharedKeys.v27404, maskMove41), (EN.Certificate.SharedKeys.v28266, maskMove42), (EN.Certificate.SharedKeys.v27528, maskMove43), (EN.Certificate.SharedKeys.v28332, maskMove44), (EN.Certificate.SharedKeys.v31301, maskMove45), (EN.Certificate.SharedKeys.v31344, maskMove46), (EN.Certificate.SharedKeys.v31641, maskMove47), (EN.Certificate.SharedKeys.v31693, maskMove48), (EN.Certificate.SharedKeys.v32136, maskMove115), (EN.Certificate.SharedKeys.v32205, maskMove26), (EN.Certificate.SharedKeys.v32260, maskMove27), (EN.Certificate.SharedKeys.v32326, maskMove28), (EN.Certificate.SharedKeys.v32365, maskMove29), (EN.Certificate.SharedKeys.v32413, maskMove30), (EN.Certificate.SharedKeys.v32461, maskMove31), (EN.Certificate.SharedKeys.v32519, maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex3 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨760, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (562215) 67108864, #[(⟨6, 760, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39459, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06039, maskMove0), (EN.Certificate.SharedKeys.v21630, maskMove1), (EN.Certificate.SharedKeys.v22070, maskMove2), (EN.Certificate.SharedKeys.v24160, maskMove3), (EN.Certificate.SharedKeys.v24282, maskMove4), (EN.Certificate.SharedKeys.v24679, maskMove5), (EN.Certificate.SharedKeys.v25853, maskMove6), (EN.Certificate.SharedKeys.v26516, maskMove7), (EN.Certificate.SharedKeys.v26747, maskMove8), (EN.Certificate.SharedKeys.v24704, maskMove9), (EN.Certificate.SharedKeys.v25857, maskMove10), (EN.Certificate.SharedKeys.v26528, maskMove11), (EN.Certificate.SharedKeys.v26759, maskMove12), (EN.Certificate.SharedKeys.v30408, maskMove13), (EN.Certificate.SharedKeys.v30451, maskMove14), (EN.Certificate.SharedKeys.v30882, maskMove15), (EN.Certificate.SharedKeys.v30934, maskMove16), (EN.Certificate.SharedKeys.v23485, maskMove17), (EN.Certificate.SharedKeys.v32052, maskMove18), (EN.Certificate.SharedKeys.v32062, maskMove110), (EN.Certificate.SharedKeys.v32123, maskMove20), (EN.Certificate.SharedKeys.v32133, maskMove113), (EN.Certificate.SharedKeys.v32202, maskMove22), (EN.Certificate.SharedKeys.v32257, maskMove23), (EN.Certificate.SharedKeys.v32323, maskMove24), (EN.Certificate.SharedKeys.v32136, maskMove115), (EN.Certificate.SharedKeys.v32205, maskMove26), (EN.Certificate.SharedKeys.v32260, maskMove27), (EN.Certificate.SharedKeys.v32326, maskMove28), (EN.Certificate.SharedKeys.v32365, maskMove29), (EN.Certificate.SharedKeys.v32413, maskMove30), (EN.Certificate.SharedKeys.v32461, maskMove31), (EN.Certificate.SharedKeys.v32519, maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06752
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06768

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 4
  source := 760
  destination := 760
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 5
  source := 1051096
  destination := 39536
  witness := ⟨#[5, 2, 3, 4, 1, 0, 6], #[5, 4, 1, 2, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 1051128
  destination := 42418
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 1052120
  destination := 42108
  witness := ⟨#[2, 0, 3, 4, 5, 1, 6], #[1, 5, 0, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 1052152
  destination := 42422
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 1067480
  destination := 44337
  witness := ⟨#[2, 0, 1, 6, 5, 3, 4], #[1, 2, 0, 5, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 1067512
  destination := 44466
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 1068504
  destination := 44342
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 1068536
  destination := 44470
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 1182168
  destination := 44337
  witness := ⟨#[2, 0, 6, 1, 5, 3, 4], #[1, 3, 0, 5, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 1182200
  destination := 44466
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 1183192
  destination := 44342
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 1183224
  destination := 44470
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 1198552
  destination := 48560
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 1198584
  destination := 48561
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 1199576
  destination := 48624
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 1199608
  destination := 48625
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1575384
  destination := 40498
  witness := ⟨#[5, 2, 3, 4, 0, 1, 6], #[4, 5, 1, 2, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1575416
  destination := 48689
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1576408
  destination := 48690
  witness := ⟨#[6, 2, 3, 4, 0, 1, 5], #[4, 5, 1, 2, 3, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1576440
  destination := 48691
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1591768
  destination := 48692
  witness := ⟨#[6, 3, 2, 4, 0, 1, 5], #[4, 5, 2, 1, 3, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1591800
  destination := 48693
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1592792
  destination := 48694
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1592824
  destination := 48695
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1706456
  destination := 48692
  witness := ⟨#[6, 3, 4, 2, 0, 1, 5], #[4, 5, 3, 1, 2, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1706488
  destination := 48693
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1707480
  destination := 48694
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1707512
  destination := 48695
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1722840
  destination := 48700
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1722872
  destination := 48701
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1723864
  destination := 48702
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1723896
  destination := 48703
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 1
  source := 7
  destination := 7
  witness := ⟨#[0, 1, 2], #[0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 2
  source := 43
  destination := 15
  witness := ⟨#[1, 2, 0, 3], #[2, 0, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 2
  source := 47
  destination := 31
  witness := ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 2
  source := 59
  destination := 31
  witness := ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 2
  source := 27
  destination := 15
  witness := ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 3
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 3
  source := 95
  destination := 63
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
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
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 3
  source := 543
  destination := 207
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 3
  source := 607
  destination := 223
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 3
  source := 799
  destination := 223
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 3
  source := 863
  destination := 255
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 3
  source := 87
  destination := 59
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 3
  source := 343
  destination := 187
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 3
  source := 599
  destination := 221
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 3
  source := 855
  destination := 254
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 3
  source := 279
  destination := 59
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 3
  source := 791
  destination := 221
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 3
  source := 535
  destination := 185
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 3
  source := 185
  destination := 185
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 4
  source := 17001
  destination := 760
  witness := ⟨#[4, 1, 2, 3, 0, 5], #[4, 1, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 17017
  destination := 5907
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 17257
  destination := 926
  witness := ⟨#[4, 0, 2, 3, 1, 5], #[1, 4, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 17273
  destination := 5911
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 19049
  destination := 1881
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 19065
  destination := 5941
  witness := ⟨#[2, 1, 0, 5, 4, 3], #[2, 1, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 19305
  destination := 1885
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 19321
  destination := 5943
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 25193
  destination := 1881
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 25209
  destination := 5941
  witness := ⟨#[2, 1, 5, 0, 4, 3], #[3, 1, 0, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 25449
  destination := 1885
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 25465
  destination := 5943
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 27241
  destination := 5948
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 27257
  destination := 5949
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 27497
  destination := 5950
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 27513
  destination := 5951
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 873
  destination := 663
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 889
  destination := 761
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 2921
  destination := 923
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 2937
  destination := 1781
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 9065
  destination := 923
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 9081
  destination := 1781
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 11113
  destination := 5873
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 11129
  destination := 5875
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 2665
  destination := 694
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 2681
  destination := 762
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 10857
  destination := 1780
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 10873
  destination := 1788
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 8809
  destination := 694
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 8825
  destination := 762
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 633
  destination := 633
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 2552
  destination := 2552
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 3576
  destination := 3064
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 18936
  destination := 6904
  witness := ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 19960
  destination := 7156
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 133624
  destination := 6904
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 134648
  destination := 7156
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 150008
  destination := 39672
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 151032
  destination := 39922
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 526840
  destination := 39537
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 527864
  destination := 41964
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 543224
  destination := 43884
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 544248
  destination := 44012
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 657912
  destination := 43884
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 5
  source := 658936
  destination := 44012
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 5
  source := 674296
  destination := 48049
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 5
  source := 675320
  destination := 48113
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 5
  source := 3544
  destination := 2862
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 5
  source := 19928
  destination := 7152
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 5
  source := 134616
  destination := 7152
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 5
  source := 151000
  destination := 39920
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 5
  source := 527832
  destination := 41954
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 5
  source := 544216
  destination := 44008
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 5
  source := 658904
  destination := 44008
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 5
  source := 675288
  destination := 48112
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 5
  source := 1052120
  destination := 42108
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 5
  source := 1576408
  destination := 48690
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 5
  source := 18904
  destination := 6826
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove115 : CheckedMaskMove where
  level := 5
  source := 149976
  destination := 39664
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove116 : CheckedMaskMove where
  level := 5
  source := 543192
  destination := 42220
  witness := ⟨#[2, 3, 0, 4, 1, 5, 6], #[2, 4, 0, 1, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove117 : CheckedMaskMove where
  level := 5
  source := 674264
  destination := 48048
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove118 : CheckedMaskMove where
  level := 5
  source := 1067480
  destination := 44337
  witness := ⟨#[3, 1, 0, 6, 4, 2, 5], #[2, 1, 5, 0, 4, 6, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨760, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-165615) 16777216, #[(⟨6, 760, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39536, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42418, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06038, maskMove0), (EN.Certificate.SharedKeys.v22041, maskMove1), (EN.Certificate.SharedKeys.v25127, maskMove2), (EN.Certificate.SharedKeys.v24545, maskMove3), (EN.Certificate.SharedKeys.v25158, maskMove4), (EN.Certificate.SharedKeys.v27399, maskMove5), (EN.Certificate.SharedKeys.v28258, maskMove6), (EN.Certificate.SharedKeys.v27513, maskMove7), (EN.Certificate.SharedKeys.v28315, maskMove8), (EN.Certificate.SharedKeys.v27404, maskMove9), (EN.Certificate.SharedKeys.v28266, maskMove10), (EN.Certificate.SharedKeys.v27528, maskMove11), (EN.Certificate.SharedKeys.v28332, maskMove12), (EN.Certificate.SharedKeys.v31301, maskMove13), (EN.Certificate.SharedKeys.v31344, maskMove14), (EN.Certificate.SharedKeys.v31641, maskMove15), (EN.Certificate.SharedKeys.v31693, maskMove16), (EN.Certificate.SharedKeys.v23485, maskMove17), (EN.Certificate.SharedKeys.v32052, maskMove18), (EN.Certificate.SharedKeys.v32062, maskMove19), (EN.Certificate.SharedKeys.v32123, maskMove20), (EN.Certificate.SharedKeys.v32133, maskMove21), (EN.Certificate.SharedKeys.v32202, maskMove22), (EN.Certificate.SharedKeys.v32257, maskMove23), (EN.Certificate.SharedKeys.v32323, maskMove24), (EN.Certificate.SharedKeys.v32136, maskMove25), (EN.Certificate.SharedKeys.v32205, maskMove26), (EN.Certificate.SharedKeys.v32260, maskMove27), (EN.Certificate.SharedKeys.v32326, maskMove28), (EN.Certificate.SharedKeys.v32365, maskMove29), (EN.Certificate.SharedKeys.v32413, maskMove30), (EN.Certificate.SharedKeys.v32461, maskMove31), (EN.Certificate.SharedKeys.v32519, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex5 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 2), #[0, 0, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-2726735) 33554432, #[(⟨3, 7, 0, 1, #[0, 0, 1]⟩, 1), (⟨3, 7, 0, 1, #[0, 0, 2]⟩, -1), (⟨4, 15, 0, 3, #[1, 0, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[0, 1, 0, 0]⟩, -1), (⟨4, 31, 1, 3, #[0, 1, 0, 0]⟩, -1), (⟨4, 63, 0, 1, #[0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00093, maskMove33), (EN.Certificate.SharedKeys.v00383, maskMove34), (EN.Certificate.SharedKeys.v00550, maskMove35), (EN.Certificate.SharedKeys.v00644, maskMove36), (EN.Certificate.SharedKeys.v00697, maskMove37)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 2), #[0, 0, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-11259031) 67108864, #[(⟨3, 7, 0, 1, #[0, 0, 1]⟩, 1), (⟨3, 7, 0, 1, #[1, 0, 1]⟩, -1), (⟨4, 15, 0, 1, #[0, 0, 1, 0]⟩, -1), (⟨4, 31, 0, 1, #[0, 1, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[0, 0, 1, 0]⟩, -1), (⟨4, 63, 0, 1, #[0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00101, maskMove33), (EN.Certificate.SharedKeys.v00308, maskMove38), (EN.Certificate.SharedKeys.v00544, maskMove39), (EN.Certificate.SharedKeys.v00550, maskMove35), (EN.Certificate.SharedKeys.v00697, maskMove37)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 2), #[0, 0, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-4269325) 67108864, #[(⟨3, 7, 0, 1, #[0, 0, 1]⟩, 1), (⟨3, 7, 0, 1, #[0, 1, 1]⟩, -1), (⟨4, 15, 0, 3, #[0, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 3, #[0, 1, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[0, 0, 1, 0]⟩, -1), (⟨4, 63, 0, 1, #[0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00096, maskMove33), (EN.Certificate.SharedKeys.v00367, maskMove40), (EN.Certificate.SharedKeys.v00544, maskMove39), (EN.Certificate.SharedKeys.v00644, maskMove36), (EN.Certificate.SharedKeys.v00697, maskMove37)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[0, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-1142585) 33554432, #[(⟨4, 15, 0, 3, #[0, 0, 0, 1]⟩, 1), (⟨4, 15, 0, 3, #[1, 0, 0, 1]⟩, -1), (⟨5, 31, 0, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 63, 0, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 63, 1, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 191, 0, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 207, 0, 6, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 6, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00384, maskMove38), (EN.Certificate.SharedKeys.v00926, maskMove41), (EN.Certificate.SharedKeys.v01500, maskMove42), (EN.Certificate.SharedKeys.v01579, maskMove43), (EN.Certificate.SharedKeys.v02325, maskMove44), (EN.Certificate.SharedKeys.v02464, maskMove45), (EN.Certificate.SharedKeys.v02885, maskMove46), (EN.Certificate.SharedKeys.v03001, maskMove47), (EN.Certificate.SharedKeys.v03444, maskMove48)]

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
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[0, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-154301) 4194304, #[(⟨4, 15, 0, 3, #[0, 0, 0, 1]⟩, 1), (⟨4, 15, 0, 3, #[0, 1, 0, 1]⟩, -1), (⟨5, 59, 0, 1, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 0, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 0, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 191, 0, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 0, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00374, maskMove38), (EN.Certificate.SharedKeys.v01123, maskMove49), (EN.Certificate.SharedKeys.v01500, maskMove42), (EN.Certificate.SharedKeys.v02087, maskMove50), (EN.Certificate.SharedKeys.v02325, maskMove44), (EN.Certificate.SharedKeys.v02592, maskMove51), (EN.Certificate.SharedKeys.v02885, maskMove46), (EN.Certificate.SharedKeys.v03198, maskMove52), (EN.Certificate.SharedKeys.v03444, maskMove48)]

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
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[0, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-32445) 16777216, #[(⟨4, 15, 0, 3, #[0, 0, 0, 1]⟩, 1), (⟨4, 15, 0, 3, #[0, 0, 1, 1]⟩, -1), (⟨5, 59, 1, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 63, 1, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 0, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 191, 0, 4, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 3, 6, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00368, maskMove38), (EN.Certificate.SharedKeys.v01205, maskMove53), (EN.Certificate.SharedKeys.v01579, maskMove43), (EN.Certificate.SharedKeys.v02087, maskMove50), (EN.Certificate.SharedKeys.v02325, maskMove44), (EN.Certificate.SharedKeys.v02741, maskMove54), (EN.Certificate.SharedKeys.v03001, maskMove47), (EN.Certificate.SharedKeys.v03198, maskMove52), (EN.Certificate.SharedKeys.v03444, maskMove48)]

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
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[0, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-669075) 16777216, #[(⟨4, 15, 0, 3, #[0, 0, 0, 1]⟩, 1), (⟨4, 15, 0, 3, #[0, 0, 0, 2]⟩, -1), (⟨5, 185, 4, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 6, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 0, 3, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 3, 6, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00365, maskMove38), (EN.Certificate.SharedKeys.v02006, maskMove55), (EN.Certificate.SharedKeys.v02464, maskMove45), (EN.Certificate.SharedKeys.v02592, maskMove51), (EN.Certificate.SharedKeys.v02885, maskMove46), (EN.Certificate.SharedKeys.v02741, maskMove54), (EN.Certificate.SharedKeys.v03001, maskMove47), (EN.Certificate.SharedKeys.v03198, maskMove52), (EN.Certificate.SharedKeys.v03444, maskMove48)]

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
  replayPatternAt 3 ⟨185, (1, 2), (2, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-1377269) 67108864, #[(⟨5, 185, 4, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 185, 4, 7, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 760, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5911, 0, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 0, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 9, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 9, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01993, maskMove56), (EN.Certificate.SharedKeys.v06050, maskMove57), (EN.Certificate.SharedKeys.v12305, maskMove58), (EN.Certificate.SharedKeys.v07244, maskMove59), (EN.Certificate.SharedKeys.v12355, maskMove60), (EN.Certificate.SharedKeys.v09524, maskMove61), (EN.Certificate.SharedKeys.v12530, maskMove62), (EN.Certificate.SharedKeys.v09838, maskMove63), (EN.Certificate.SharedKeys.v12623, maskMove64), (EN.Certificate.SharedKeys.v09584, maskMove65), (EN.Certificate.SharedKeys.v12575, maskMove66), (EN.Certificate.SharedKeys.v09964, maskMove67), (EN.Certificate.SharedKeys.v12719, maskMove68), (EN.Certificate.SharedKeys.v12794, maskMove69), (EN.Certificate.SharedKeys.v13018, maskMove70), (EN.Certificate.SharedKeys.v13103, maskMove71), (EN.Certificate.SharedKeys.v13377, maskMove72)]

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
  replayPatternAt 3 ⟨185, (1, 2), (2, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-54975) 8388608, #[(⟨5, 185, 4, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 185, 4, 7, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 663, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 926, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 0, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5873, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 2, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5911, 0, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 5, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 0, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 7, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 6, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 9, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02002, maskMove56), (EN.Certificate.SharedKeys.v04811, maskMove73), (EN.Certificate.SharedKeys.v06183, maskMove74), (EN.Certificate.SharedKeys.v07119, maskMove75), (EN.Certificate.SharedKeys.v08832, maskMove76), (EN.Certificate.SharedKeys.v07171, maskMove77), (EN.Certificate.SharedKeys.v08881, maskMove78), (EN.Certificate.SharedKeys.v11995, maskMove79), (EN.Certificate.SharedKeys.v12126, maskMove80), (EN.Certificate.SharedKeys.v07244, maskMove59), (EN.Certificate.SharedKeys.v12355, maskMove60), (EN.Certificate.SharedKeys.v09838, maskMove63), (EN.Certificate.SharedKeys.v12623, maskMove64), (EN.Certificate.SharedKeys.v09964, maskMove67), (EN.Certificate.SharedKeys.v12719, maskMove68), (EN.Certificate.SharedKeys.v13103, maskMove71), (EN.Certificate.SharedKeys.v13377, maskMove72)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨185, (1, 2), (2, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (119989) 16777216, #[(⟨5, 185, 4, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 185, 4, 7, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 694, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 0, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1780, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 2, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 2, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5941, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 5, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 0, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 9, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 6, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 9, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01998, maskMove56), (EN.Certificate.SharedKeys.v05075, maskMove81), (EN.Certificate.SharedKeys.v06341, maskMove82), (EN.Certificate.SharedKeys.v07119, maskMove75), (EN.Certificate.SharedKeys.v08832, maskMove76), (EN.Certificate.SharedKeys.v08603, maskMove83), (EN.Certificate.SharedKeys.v09148, maskMove84), (EN.Certificate.SharedKeys.v11995, maskMove79), (EN.Certificate.SharedKeys.v12126, maskMove80), (EN.Certificate.SharedKeys.v09524, maskMove61), (EN.Certificate.SharedKeys.v12530, maskMove62), (EN.Certificate.SharedKeys.v09838, maskMove63), (EN.Certificate.SharedKeys.v12623, maskMove64), (EN.Certificate.SharedKeys.v12794, maskMove69), (EN.Certificate.SharedKeys.v13018, maskMove70), (EN.Certificate.SharedKeys.v13103, maskMove71), (EN.Certificate.SharedKeys.v13377, maskMove72)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨185, (1, 2), (2, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-1226041) 67108864, #[(⟨5, 185, 4, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 185, 4, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 694, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1780, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 2, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 2, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5941, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 7, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 9, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 6, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 9, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01995, maskMove56), (EN.Certificate.SharedKeys.v05138, maskMove85), (EN.Certificate.SharedKeys.v06376, maskMove86), (EN.Certificate.SharedKeys.v07171, maskMove77), (EN.Certificate.SharedKeys.v08881, maskMove78), (EN.Certificate.SharedKeys.v08603, maskMove83), (EN.Certificate.SharedKeys.v09148, maskMove84), (EN.Certificate.SharedKeys.v11995, maskMove79), (EN.Certificate.SharedKeys.v12126, maskMove80), (EN.Certificate.SharedKeys.v09584, maskMove65), (EN.Certificate.SharedKeys.v12575, maskMove66), (EN.Certificate.SharedKeys.v09964, maskMove67), (EN.Certificate.SharedKeys.v12719, maskMove68), (EN.Certificate.SharedKeys.v12794, maskMove69), (EN.Certificate.SharedKeys.v13018, maskMove70), (EN.Certificate.SharedKeys.v13103, maskMove71), (EN.Certificate.SharedKeys.v13377, maskMove72)]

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
  replayPatternAt 3 ⟨185, (1, 2), (2, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-1342803) 33554432, #[(⟨5, 185, 4, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 185, 4, 7, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 633, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5907, 0, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 761, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5911, 0, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5941, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 5, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 0, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 6, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5941, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 7, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 9, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 6, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 9, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02007, maskMove56), (EN.Certificate.SharedKeys.v04550, maskMove87), (EN.Certificate.SharedKeys.v06183, maskMove74), (EN.Certificate.SharedKeys.v06341, maskMove82), (EN.Certificate.SharedKeys.v08832, maskMove76), (EN.Certificate.SharedKeys.v06376, maskMove86), (EN.Certificate.SharedKeys.v08881, maskMove78), (EN.Certificate.SharedKeys.v09148, maskMove84), (EN.Certificate.SharedKeys.v12126, maskMove80), (EN.Certificate.SharedKeys.v12305, maskMove58), (EN.Certificate.SharedKeys.v12355, maskMove60), (EN.Certificate.SharedKeys.v12530, maskMove62), (EN.Certificate.SharedKeys.v12623, maskMove64), (EN.Certificate.SharedKeys.v12575, maskMove66), (EN.Certificate.SharedKeys.v12719, maskMove68), (EN.Certificate.SharedKeys.v13018, maskMove70), (EN.Certificate.SharedKeys.v13377, maskMove72)]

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
  replayPatternAt 4 ⟨760, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-444457) 67108864, #[(⟨6, 760, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2552, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42418, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06050, maskMove0), (EN.Certificate.SharedKeys.v16523, maskMove88), (EN.Certificate.SharedKeys.v17291, maskMove89), (EN.Certificate.SharedKeys.v18625, maskMove90), (EN.Certificate.SharedKeys.v19534, maskMove91), (EN.Certificate.SharedKeys.v18629, maskMove92), (EN.Certificate.SharedKeys.v19543, maskMove93), (EN.Certificate.SharedKeys.v22906, maskMove94), (EN.Certificate.SharedKeys.v23272, maskMove95), (EN.Certificate.SharedKeys.v22077, maskMove96), (EN.Certificate.SharedKeys.v24284, maskMove97), (EN.Certificate.SharedKeys.v25854, maskMove98), (EN.Certificate.SharedKeys.v26750, maskMove99), (EN.Certificate.SharedKeys.v25862, maskMove100), (EN.Certificate.SharedKeys.v26765, maskMove101), (EN.Certificate.SharedKeys.v30452, maskMove102), (EN.Certificate.SharedKeys.v30935, maskMove103), (EN.Certificate.SharedKeys.v25130, maskMove2), (EN.Certificate.SharedKeys.v25162, maskMove4), (EN.Certificate.SharedKeys.v28263, maskMove6), (EN.Certificate.SharedKeys.v28320, maskMove8), (EN.Certificate.SharedKeys.v28270, maskMove10), (EN.Certificate.SharedKeys.v28337, maskMove12), (EN.Certificate.SharedKeys.v31345, maskMove14), (EN.Certificate.SharedKeys.v31694, maskMove16), (EN.Certificate.SharedKeys.v32053, maskMove18), (EN.Certificate.SharedKeys.v32124, maskMove20), (EN.Certificate.SharedKeys.v32203, maskMove22), (EN.Certificate.SharedKeys.v32324, maskMove24), (EN.Certificate.SharedKeys.v32206, maskMove26), (EN.Certificate.SharedKeys.v32327, maskMove28), (EN.Certificate.SharedKeys.v32414, maskMove30), (EN.Certificate.SharedKeys.v32520, maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨760, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (522455) 67108864, #[(⟨6, 760, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39920, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06049, maskMove0), (EN.Certificate.SharedKeys.v16728, maskMove104), (EN.Certificate.SharedKeys.v17291, maskMove89), (EN.Certificate.SharedKeys.v19394, maskMove105), (EN.Certificate.SharedKeys.v19534, maskMove91), (EN.Certificate.SharedKeys.v19398, maskMove106), (EN.Certificate.SharedKeys.v19543, maskMove93), (EN.Certificate.SharedKeys.v23211, maskMove107), (EN.Certificate.SharedKeys.v23272, maskMove95), (EN.Certificate.SharedKeys.v24168, maskMove108), (EN.Certificate.SharedKeys.v24284, maskMove97), (EN.Certificate.SharedKeys.v26519, maskMove109), (EN.Certificate.SharedKeys.v26750, maskMove99), (EN.Certificate.SharedKeys.v26534, maskMove110), (EN.Certificate.SharedKeys.v26765, maskMove101), (EN.Certificate.SharedKeys.v30886, maskMove111), (EN.Certificate.SharedKeys.v30935, maskMove103), (EN.Certificate.SharedKeys.v24548, maskMove112), (EN.Certificate.SharedKeys.v25162, maskMove4), (EN.Certificate.SharedKeys.v27517, maskMove7), (EN.Certificate.SharedKeys.v28320, maskMove8), (EN.Certificate.SharedKeys.v27532, maskMove11), (EN.Certificate.SharedKeys.v28337, maskMove12), (EN.Certificate.SharedKeys.v31645, maskMove15), (EN.Certificate.SharedKeys.v31694, maskMove16), (EN.Certificate.SharedKeys.v32080, maskMove113), (EN.Certificate.SharedKeys.v32124, maskMove20), (EN.Certificate.SharedKeys.v32258, maskMove23), (EN.Certificate.SharedKeys.v32324, maskMove24), (EN.Certificate.SharedKeys.v32261, maskMove27), (EN.Certificate.SharedKeys.v32327, maskMove28), (EN.Certificate.SharedKeys.v32462, maskMove31), (EN.Certificate.SharedKeys.v32520, maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨760, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (3515) 2097152, #[(⟨6, 760, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6826, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39920, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06048, maskMove0), (EN.Certificate.SharedKeys.v17992, maskMove114), (EN.Certificate.SharedKeys.v18625, maskMove90), (EN.Certificate.SharedKeys.v19394, maskMove105), (EN.Certificate.SharedKeys.v19534, maskMove91), (EN.Certificate.SharedKeys.v22668, maskMove115), (EN.Certificate.SharedKeys.v22906, maskMove94), (EN.Certificate.SharedKeys.v23211, maskMove107), (EN.Certificate.SharedKeys.v23272, maskMove95), (EN.Certificate.SharedKeys.v24676, maskMove116), (EN.Certificate.SharedKeys.v25854, maskMove98), (EN.Certificate.SharedKeys.v26519, maskMove109), (EN.Certificate.SharedKeys.v26750, maskMove99), (EN.Certificate.SharedKeys.v30412, maskMove117), (EN.Certificate.SharedKeys.v30452, maskMove102), (EN.Certificate.SharedKeys.v30886, maskMove111), (EN.Certificate.SharedKeys.v30935, maskMove103), (EN.Certificate.SharedKeys.v27400, maskMove118), (EN.Certificate.SharedKeys.v28263, maskMove6), (EN.Certificate.SharedKeys.v27517, maskMove7), (EN.Certificate.SharedKeys.v28320, maskMove8), (EN.Certificate.SharedKeys.v31305, maskMove13), (EN.Certificate.SharedKeys.v31345, maskMove14), (EN.Certificate.SharedKeys.v31645, maskMove15), (EN.Certificate.SharedKeys.v31694, maskMove16), (EN.Certificate.SharedKeys.v32152, maskMove21), (EN.Certificate.SharedKeys.v32203, maskMove22), (EN.Certificate.SharedKeys.v32258, maskMove23), (EN.Certificate.SharedKeys.v32324, maskMove24), (EN.Certificate.SharedKeys.v32366, maskMove29), (EN.Certificate.SharedKeys.v32414, maskMove30), (EN.Certificate.SharedKeys.v32462, maskMove31), (EN.Certificate.SharedKeys.v32520, maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06768
end
