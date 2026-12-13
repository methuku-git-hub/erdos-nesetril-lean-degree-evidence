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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P009
public import ENReplay.Keys.P010
public import ENReplay.Keys.P011
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P014
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P022
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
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
public import ENReplay.Keys.P049
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031
public import ENReplay.Keys.P002
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows05312

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 3
  source := 187
  destination := 187
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 4
  source := 17003
  destination := 1780
  witness := ⟨#[3, 1, 2, 4, 0, 5], #[4, 1, 2, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 17019
  destination := 5911
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 4
  source := 17259
  destination := 1885
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 4
  source := 17275
  destination := 5943
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 4
  source := 19051
  destination := 1885
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 19067
  destination := 5943
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 4
  source := 19307
  destination := 2013
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 4
  source := 19323
  destination := 6007
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 4
  source := 25195
  destination := 5948
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 25211
  destination := 5949
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 25451
  destination := 6010
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 25467
  destination := 6011
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 4
  source := 27243
  destination := 6010
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 27259
  destination := 6011
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 4
  source := 27499
  destination := 6014
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 27515
  destination := 6015
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 3
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 383
  destination := 255
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 2175
  destination := 703
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 2431
  destination := 767
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 8319
  destination := 703
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 8575
  destination := 767
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 10367
  destination := 1759
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 10623
  destination := 1791
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 16511
  destination := 927
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 16767
  destination := 959
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 18559
  destination := 1887
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 18815
  destination := 1919
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 24703
  destination := 1887
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 4
  source := 24959
  destination := 1919
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 4
  source := 26751
  destination := 2015
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 4
  source := 27007
  destination := 2047
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 4
  source := 2159
  destination := 695
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 4
  source := 2415
  destination := 763
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 4
  source := 10351
  destination := 1751
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 4
  source := 10607
  destination := 1789
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 4
  source := 18543
  destination := 1885
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 4
  source := 18799
  destination := 1917
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 4
  source := 26735
  destination := 2014
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 4
  source := 26991
  destination := 2046
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 4
  source := 367
  destination := 247
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 4
  source := 8559
  destination := 763
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 4
  source := 16751
  destination := 957
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 4
  source := 24943
  destination := 1917
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 4
  source := 8303
  destination := 695
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 4
  source := 24687
  destination := 1885
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 4
  source := 16495
  destination := 923
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 4
  source := 695
  destination := 695
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 2423
  destination := 2423
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 3447
  destination := 2927
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 18807
  destination := 2939
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 19831
  destination := 6895
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 133495
  destination := 6831
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 134519
  destination := 7087
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 149879
  destination := 39535
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 150903
  destination := 39663
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 526711
  destination := 6845
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 527735
  destination := 39543
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 543095
  destination := 7101
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 544119
  destination := 39671
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 657783
  destination := 43823
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 658807
  destination := 43887
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 674167
  destination := 43895
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 675191
  destination := 44015
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 1050999
  destination := 41955
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 1052023
  destination := 41959
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 1067383
  destination := 42223
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 1068407
  destination := 44007
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1182071
  destination := 44009
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1183095
  destination := 44011
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1198455
  destination := 44463
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1199479
  destination := 44527
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1575287
  destination := 44343
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1576311
  destination := 44471
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1591671
  destination := 44407
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1592695
  destination := 44535
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1706359
  destination := 44537
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1707383
  destination := 44539
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1722743
  destination := 44541
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 1723767
  destination := 44543
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 3415
  destination := 2547
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 19799
  destination := 6891
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 134487
  destination := 6893
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 150871
  destination := 39659
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 527703
  destination := 39539
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 544087
  destination := 39667
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 658775
  destination := 43885
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 675159
  destination := 44014
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 1051991
  destination := 39542
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 1068375
  destination := 43879
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 1183063
  destination := 43893
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 1199447
  destination := 44526
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 1576279
  destination := 44470
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 1592663
  destination := 44534
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 1707351
  destination := 44538
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 1723735
  destination := 44542
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 18775
  destination := 2923
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 149847
  destination := 39527
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 543063
  destination := 7093
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 5
  source := 674135
  destination := 43894
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 5
  source := 1067351
  destination := 42219
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 5
  source := 1198423
  destination := 44462
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 5
  source := 1591639
  destination := 44406
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 5
  source := 1722711
  destination := 44540
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 5
  source := 133463
  destination := 6823
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 5
  source := 657751
  destination := 43821
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 5
  source := 1182039
  destination := 43889
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 5
  source := 1706327
  destination := 44536
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 5
  source := 526679
  destination := 6830
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 5
  source := 1575255
  destination := 44342
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 5
  source := 1050967
  destination := 39526
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 4
  source := 875
  destination := 695
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 4
  source := 891
  destination := 763
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove115 : CheckedMaskMove where
  level := 4
  source := 2923
  destination := 955
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove116 : CheckedMaskMove where
  level := 4
  source := 2939
  destination := 1783
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove117 : CheckedMaskMove where
  level := 4
  source := 9067
  destination := 1781
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove118 : CheckedMaskMove where
  level := 4
  source := 9083
  destination := 1789
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove119 : CheckedMaskMove where
  level := 4
  source := 11115
  destination := 5875
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove120 : CheckedMaskMove where
  level := 4
  source := 11131
  destination := 5879
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove121 : CheckedMaskMove where
  level := 4
  source := 635
  destination := 635
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove122 : CheckedMaskMove where
  level := 4
  source := 2683
  destination := 763
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove123 : CheckedMaskMove where
  level := 4
  source := 8827
  destination := 766
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove124 : CheckedMaskMove where
  level := 4
  source := 10875
  destination := 1789
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove125 : CheckedMaskMove where
  level := 4
  source := 2667
  destination := 695
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove126 : CheckedMaskMove where
  level := 4
  source := 10859
  destination := 1781
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove127 : CheckedMaskMove where
  level := 4
  source := 8811
  destination := 758
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-269335) 8388608, #[(⟨5, 187, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 187, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1780, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5948, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02056, maskMove0), (EN.Certificate.SharedKeys.v08634, maskMove1), (EN.Certificate.SharedKeys.v12381, maskMove2), (EN.Certificate.SharedKeys.v09881, maskMove3), (EN.Certificate.SharedKeys.v12653, maskMove4), (EN.Certificate.SharedKeys.v09882, maskMove5), (EN.Certificate.SharedKeys.v12654, maskMove6), (EN.Certificate.SharedKeys.v11020, maskMove7), (EN.Certificate.SharedKeys.v13423, maskMove8), (EN.Certificate.SharedKeys.v12755, maskMove9), (EN.Certificate.SharedKeys.v12883, maskMove10), (EN.Certificate.SharedKeys.v13467, maskMove11), (EN.Certificate.SharedKeys.v13670, maskMove12), (EN.Certificate.SharedKeys.v13469, maskMove13), (EN.Certificate.SharedKeys.v13672, maskMove14), (EN.Certificate.SharedKeys.v13975, maskMove15), (EN.Certificate.SharedKeys.v14251, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-190625) 16777216, #[(⟨5, 63, 1, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 63, 1, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 127, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1759, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1791, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 927, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01596, maskMove17), (EN.Certificate.SharedKeys.v04171, maskMove18), (EN.Certificate.SharedKeys.v04415, maskMove19), (EN.Certificate.SharedKeys.v05724, maskMove20), (EN.Certificate.SharedKeys.v06886, maskMove21), (EN.Certificate.SharedKeys.v05776, maskMove22), (EN.Certificate.SharedKeys.v06931, maskMove23), (EN.Certificate.SharedKeys.v08505, maskMove24), (EN.Certificate.SharedKeys.v09428, maskMove25), (EN.Certificate.SharedKeys.v07369, maskMove26), (EN.Certificate.SharedKeys.v08003, maskMove27), (EN.Certificate.SharedKeys.v10127, maskMove28), (EN.Certificate.SharedKeys.v10814, maskMove29), (EN.Certificate.SharedKeys.v10173, maskMove30), (EN.Certificate.SharedKeys.v10867, maskMove31), (EN.Certificate.SharedKeys.v11384, maskMove32), (EN.Certificate.SharedKeys.v11721, maskMove33)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-51667) 33554432, #[(⟨5, 63, 1, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 63, 1, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 695, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2046, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01587, maskMove17), (EN.Certificate.SharedKeys.v05246, maskMove34), (EN.Certificate.SharedKeys.v05724, maskMove20), (EN.Certificate.SharedKeys.v06484, maskMove35), (EN.Certificate.SharedKeys.v06886, maskMove21), (EN.Certificate.SharedKeys.v08369, maskMove36), (EN.Certificate.SharedKeys.v08505, maskMove24), (EN.Certificate.SharedKeys.v09247, maskMove37), (EN.Certificate.SharedKeys.v09428, maskMove25), (EN.Certificate.SharedKeys.v09879, maskMove38), (EN.Certificate.SharedKeys.v10127, maskMove28), (EN.Certificate.SharedKeys.v10505, maskMove39), (EN.Certificate.SharedKeys.v10814, maskMove29), (EN.Certificate.SharedKeys.v11159, maskMove40), (EN.Certificate.SharedKeys.v11384, maskMove32), (EN.Certificate.SharedKeys.v11566, maskMove41), (EN.Certificate.SharedKeys.v11721, maskMove33)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-589759) 67108864, #[(⟨5, 63, 1, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 63, 1, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 247, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 959, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01591, maskMove17), (EN.Certificate.SharedKeys.v04295, maskMove42), (EN.Certificate.SharedKeys.v04415, maskMove19), (EN.Certificate.SharedKeys.v06484, maskMove35), (EN.Certificate.SharedKeys.v06886, maskMove21), (EN.Certificate.SharedKeys.v06538, maskMove43), (EN.Certificate.SharedKeys.v06931, maskMove23), (EN.Certificate.SharedKeys.v09247, maskMove37), (EN.Certificate.SharedKeys.v09428, maskMove25), (EN.Certificate.SharedKeys.v07693, maskMove44), (EN.Certificate.SharedKeys.v08003, maskMove27), (EN.Certificate.SharedKeys.v10505, maskMove39), (EN.Certificate.SharedKeys.v10814, maskMove29), (EN.Certificate.SharedKeys.v10601, maskMove45), (EN.Certificate.SharedKeys.v10867, maskMove31), (EN.Certificate.SharedKeys.v11566, maskMove41), (EN.Certificate.SharedKeys.v11721, maskMove33)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-284385) 16777216, #[(⟨5, 63, 1, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 63, 1, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 695, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01586, maskMove17), (EN.Certificate.SharedKeys.v05335, maskMove46), (EN.Certificate.SharedKeys.v05776, maskMove22), (EN.Certificate.SharedKeys.v06538, maskMove43), (EN.Certificate.SharedKeys.v06931, maskMove23), (EN.Certificate.SharedKeys.v08369, maskMove36), (EN.Certificate.SharedKeys.v08505, maskMove24), (EN.Certificate.SharedKeys.v09247, maskMove37), (EN.Certificate.SharedKeys.v09428, maskMove25), (EN.Certificate.SharedKeys.v09961, maskMove47), (EN.Certificate.SharedKeys.v10173, maskMove30), (EN.Certificate.SharedKeys.v10601, maskMove45), (EN.Certificate.SharedKeys.v10867, maskMove31), (EN.Certificate.SharedKeys.v11159, maskMove40), (EN.Certificate.SharedKeys.v11384, maskMove32), (EN.Certificate.SharedKeys.v11566, maskMove41), (EN.Certificate.SharedKeys.v11721, maskMove33)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-1236649) 67108864, #[(⟨5, 63, 1, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 63, 1, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 923, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 927, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 959, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01585, maskMove17), (EN.Certificate.SharedKeys.v07170, maskMove48), (EN.Certificate.SharedKeys.v07369, maskMove26), (EN.Certificate.SharedKeys.v07693, maskMove44), (EN.Certificate.SharedKeys.v08003, maskMove27), (EN.Certificate.SharedKeys.v09879, maskMove38), (EN.Certificate.SharedKeys.v10127, maskMove28), (EN.Certificate.SharedKeys.v10505, maskMove39), (EN.Certificate.SharedKeys.v10814, maskMove29), (EN.Certificate.SharedKeys.v09961, maskMove47), (EN.Certificate.SharedKeys.v10173, maskMove30), (EN.Certificate.SharedKeys.v10601, maskMove45), (EN.Certificate.SharedKeys.v10867, maskMove31), (EN.Certificate.SharedKeys.v11159, maskMove40), (EN.Certificate.SharedKeys.v11384, maskMove32), (EN.Certificate.SharedKeys.v11566, maskMove41), (EN.Certificate.SharedKeys.v11721, maskMove33)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-6307) 262144, #[(⟨6, 695, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05247, maskMove49), (EN.Certificate.SharedKeys.v16308, maskMove50), (EN.Certificate.SharedKeys.v16974, maskMove51), (EN.Certificate.SharedKeys.v17090, maskMove52), (EN.Certificate.SharedKeys.v18562, maskMove53), (EN.Certificate.SharedKeys.v18160, maskMove54), (EN.Certificate.SharedKeys.v18890, maskMove55), (EN.Certificate.SharedKeys.v21993, maskMove56), (EN.Certificate.SharedKeys.v22616, maskMove57), (EN.Certificate.SharedKeys.v18311, maskMove58), (EN.Certificate.SharedKeys.v22285, maskMove59), (EN.Certificate.SharedKeys.v19236, maskMove60), (EN.Certificate.SharedKeys.v22855, maskMove61), (EN.Certificate.SharedKeys.v25700, maskMove62), (EN.Certificate.SharedKeys.v25926, maskMove63), (EN.Certificate.SharedKeys.v26243, maskMove64), (EN.Certificate.SharedKeys.v26925, maskMove65), (EN.Certificate.SharedKeys.v24176, maskMove66), (EN.Certificate.SharedKeys.v24238, maskMove67), (EN.Certificate.SharedKeys.v24815, maskMove68), (EN.Certificate.SharedKeys.v26460, maskMove69), (EN.Certificate.SharedKeys.v26543, maskMove70), (EN.Certificate.SharedKeys.v26654, maskMove71), (EN.Certificate.SharedKeys.v28208, maskMove72), (EN.Certificate.SharedKeys.v28973, maskMove73), (EN.Certificate.SharedKeys.v27579, maskMove74), (EN.Certificate.SharedKeys.v28394, maskMove75), (EN.Certificate.SharedKeys.v27895, maskMove76), (EN.Certificate.SharedKeys.v29063, maskMove77), (EN.Certificate.SharedKeys.v29179, maskMove78), (EN.Certificate.SharedKeys.v29323, maskMove79), (EN.Certificate.SharedKeys.v29467, maskMove80), (EN.Certificate.SharedKeys.v29636, maskMove81)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-1075697) 67108864, #[(⟨6, 695, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05246, maskMove49), (EN.Certificate.SharedKeys.v16438, maskMove82), (EN.Certificate.SharedKeys.v16974, maskMove51), (EN.Certificate.SharedKeys.v18407, maskMove83), (EN.Certificate.SharedKeys.v18562, maskMove53), (EN.Certificate.SharedKeys.v18468, maskMove84), (EN.Certificate.SharedKeys.v18890, maskMove55), (EN.Certificate.SharedKeys.v22548, maskMove85), (EN.Certificate.SharedKeys.v22616, maskMove57), (EN.Certificate.SharedKeys.v22119, maskMove86), (EN.Certificate.SharedKeys.v22285, maskMove59), (EN.Certificate.SharedKeys.v22767, maskMove87), (EN.Certificate.SharedKeys.v22855, maskMove61), (EN.Certificate.SharedKeys.v25870, maskMove88), (EN.Certificate.SharedKeys.v25926, maskMove63), (EN.Certificate.SharedKeys.v26847, maskMove89), (EN.Certificate.SharedKeys.v26925, maskMove65), (EN.Certificate.SharedKeys.v22227, maskMove90), (EN.Certificate.SharedKeys.v24238, maskMove67), (EN.Certificate.SharedKeys.v25784, maskMove91), (EN.Certificate.SharedKeys.v26460, maskMove69), (EN.Certificate.SharedKeys.v26108, maskMove92), (EN.Certificate.SharedKeys.v26654, maskMove71), (EN.Certificate.SharedKeys.v28927, maskMove93), (EN.Certificate.SharedKeys.v28973, maskMove73), (EN.Certificate.SharedKeys.v28328, maskMove94), (EN.Certificate.SharedKeys.v28394, maskMove75), (EN.Certificate.SharedKeys.v29020, maskMove95), (EN.Certificate.SharedKeys.v29063, maskMove77), (EN.Certificate.SharedKeys.v29245, maskMove96), (EN.Certificate.SharedKeys.v29323, maskMove79), (EN.Certificate.SharedKeys.v29545, maskMove97), (EN.Certificate.SharedKeys.v29636, maskMove81)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-24081) 4194304, #[(⟨6, 695, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2923, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05245, maskMove49), (EN.Certificate.SharedKeys.v16883, maskMove98), (EN.Certificate.SharedKeys.v17090, maskMove52), (EN.Certificate.SharedKeys.v18407, maskMove83), (EN.Certificate.SharedKeys.v18562, maskMove53), (EN.Certificate.SharedKeys.v21862, maskMove99), (EN.Certificate.SharedKeys.v21993, maskMove56), (EN.Certificate.SharedKeys.v22548, maskMove85), (EN.Certificate.SharedKeys.v22616, maskMove57), (EN.Certificate.SharedKeys.v19065, maskMove100), (EN.Certificate.SharedKeys.v19236, maskMove60), (EN.Certificate.SharedKeys.v22767, maskMove87), (EN.Certificate.SharedKeys.v22855, maskMove61), (EN.Certificate.SharedKeys.v26177, maskMove101), (EN.Certificate.SharedKeys.v26243, maskMove64), (EN.Certificate.SharedKeys.v26847, maskMove89), (EN.Certificate.SharedKeys.v26925, maskMove65), (EN.Certificate.SharedKeys.v24657, maskMove102), (EN.Certificate.SharedKeys.v24815, maskMove68), (EN.Certificate.SharedKeys.v25784, maskMove91), (EN.Certificate.SharedKeys.v26460, maskMove69), (EN.Certificate.SharedKeys.v28142, maskMove103), (EN.Certificate.SharedKeys.v28208, maskMove72), (EN.Certificate.SharedKeys.v28927, maskMove93), (EN.Certificate.SharedKeys.v28973, maskMove73), (EN.Certificate.SharedKeys.v27829, maskMove104), (EN.Certificate.SharedKeys.v27895, maskMove76), (EN.Certificate.SharedKeys.v29020, maskMove95), (EN.Certificate.SharedKeys.v29063, maskMove77), (EN.Certificate.SharedKeys.v29389, maskMove105), (EN.Certificate.SharedKeys.v29467, maskMove80), (EN.Certificate.SharedKeys.v29545, maskMove97), (EN.Certificate.SharedKeys.v29636, maskMove81)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-317619) 67108864, #[(⟨6, 695, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 0, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6823, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05244, maskMove49), (EN.Certificate.SharedKeys.v17946, maskMove106), (EN.Certificate.SharedKeys.v18160, maskMove54), (EN.Certificate.SharedKeys.v18468, maskMove84), (EN.Certificate.SharedKeys.v18890, maskMove55), (EN.Certificate.SharedKeys.v21862, maskMove99), (EN.Certificate.SharedKeys.v21993, maskMove56), (EN.Certificate.SharedKeys.v22548, maskMove85), (EN.Certificate.SharedKeys.v22616, maskMove57), (EN.Certificate.SharedKeys.v25672, maskMove107), (EN.Certificate.SharedKeys.v25700, maskMove62), (EN.Certificate.SharedKeys.v25870, maskMove88), (EN.Certificate.SharedKeys.v25926, maskMove63), (EN.Certificate.SharedKeys.v26177, maskMove101), (EN.Certificate.SharedKeys.v26243, maskMove64), (EN.Certificate.SharedKeys.v26847, maskMove89), (EN.Certificate.SharedKeys.v26925, maskMove65), (EN.Certificate.SharedKeys.v25983, maskMove108), (EN.Certificate.SharedKeys.v26543, maskMove70), (EN.Certificate.SharedKeys.v26108, maskMove92), (EN.Certificate.SharedKeys.v26654, maskMove71), (EN.Certificate.SharedKeys.v28142, maskMove103), (EN.Certificate.SharedKeys.v28208, maskMove72), (EN.Certificate.SharedKeys.v28927, maskMove93), (EN.Certificate.SharedKeys.v28973, maskMove73), (EN.Certificate.SharedKeys.v29113, maskMove109), (EN.Certificate.SharedKeys.v29179, maskMove78), (EN.Certificate.SharedKeys.v29245, maskMove96), (EN.Certificate.SharedKeys.v29323, maskMove79), (EN.Certificate.SharedKeys.v29389, maskMove105), (EN.Certificate.SharedKeys.v29467, maskMove80), (EN.Certificate.SharedKeys.v29545, maskMove97), (EN.Certificate.SharedKeys.v29636, maskMove81)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-1072625) 16777216, #[(⟨6, 695, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6830, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05243, maskMove49), (EN.Certificate.SharedKeys.v18132, maskMove110), (EN.Certificate.SharedKeys.v18311, maskMove58), (EN.Certificate.SharedKeys.v22119, maskMove86), (EN.Certificate.SharedKeys.v22285, maskMove59), (EN.Certificate.SharedKeys.v19065, maskMove100), (EN.Certificate.SharedKeys.v19236, maskMove60), (EN.Certificate.SharedKeys.v22767, maskMove87), (EN.Certificate.SharedKeys.v22855, maskMove61), (EN.Certificate.SharedKeys.v25672, maskMove107), (EN.Certificate.SharedKeys.v25700, maskMove62), (EN.Certificate.SharedKeys.v25870, maskMove88), (EN.Certificate.SharedKeys.v25926, maskMove63), (EN.Certificate.SharedKeys.v26177, maskMove101), (EN.Certificate.SharedKeys.v26243, maskMove64), (EN.Certificate.SharedKeys.v26847, maskMove89), (EN.Certificate.SharedKeys.v26925, maskMove65), (EN.Certificate.SharedKeys.v27524, maskMove111), (EN.Certificate.SharedKeys.v27579, maskMove74), (EN.Certificate.SharedKeys.v28328, maskMove94), (EN.Certificate.SharedKeys.v28394, maskMove75), (EN.Certificate.SharedKeys.v27829, maskMove104), (EN.Certificate.SharedKeys.v27895, maskMove76), (EN.Certificate.SharedKeys.v29020, maskMove95), (EN.Certificate.SharedKeys.v29063, maskMove77), (EN.Certificate.SharedKeys.v29113, maskMove109), (EN.Certificate.SharedKeys.v29179, maskMove78), (EN.Certificate.SharedKeys.v29245, maskMove96), (EN.Certificate.SharedKeys.v29323, maskMove79), (EN.Certificate.SharedKeys.v29389, maskMove105), (EN.Certificate.SharedKeys.v29467, maskMove80), (EN.Certificate.SharedKeys.v29545, maskMove97), (EN.Certificate.SharedKeys.v29636, maskMove81)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-1070643) 67108864, #[(⟨6, 695, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39526, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05242, maskMove49), (EN.Certificate.SharedKeys.v21823, maskMove112), (EN.Certificate.SharedKeys.v24176, maskMove66), (EN.Certificate.SharedKeys.v22227, maskMove90), (EN.Certificate.SharedKeys.v24238, maskMove67), (EN.Certificate.SharedKeys.v24657, maskMove102), (EN.Certificate.SharedKeys.v24815, maskMove68), (EN.Certificate.SharedKeys.v25784, maskMove91), (EN.Certificate.SharedKeys.v26460, maskMove69), (EN.Certificate.SharedKeys.v25983, maskMove108), (EN.Certificate.SharedKeys.v26543, maskMove70), (EN.Certificate.SharedKeys.v26108, maskMove92), (EN.Certificate.SharedKeys.v26654, maskMove71), (EN.Certificate.SharedKeys.v28142, maskMove103), (EN.Certificate.SharedKeys.v28208, maskMove72), (EN.Certificate.SharedKeys.v28927, maskMove93), (EN.Certificate.SharedKeys.v28973, maskMove73), (EN.Certificate.SharedKeys.v27524, maskMove111), (EN.Certificate.SharedKeys.v27579, maskMove74), (EN.Certificate.SharedKeys.v28328, maskMove94), (EN.Certificate.SharedKeys.v28394, maskMove75), (EN.Certificate.SharedKeys.v27829, maskMove104), (EN.Certificate.SharedKeys.v27895, maskMove76), (EN.Certificate.SharedKeys.v29020, maskMove95), (EN.Certificate.SharedKeys.v29063, maskMove77), (EN.Certificate.SharedKeys.v29113, maskMove109), (EN.Certificate.SharedKeys.v29179, maskMove78), (EN.Certificate.SharedKeys.v29245, maskMove96), (EN.Certificate.SharedKeys.v29323, maskMove79), (EN.Certificate.SharedKeys.v29389, maskMove105), (EN.Certificate.SharedKeys.v29467, maskMove80), (EN.Certificate.SharedKeys.v29545, maskMove97), (EN.Certificate.SharedKeys.v29636, maskMove81)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (25449) 67108864, #[(⟨5, 187, 0, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02079, maskMove0), (EN.Certificate.SharedKeys.v05254, maskMove113), (EN.Certificate.SharedKeys.v06429, maskMove114), (EN.Certificate.SharedKeys.v07527, maskMove115), (EN.Certificate.SharedKeys.v08933, maskMove116), (EN.Certificate.SharedKeys.v08675, maskMove117), (EN.Certificate.SharedKeys.v09195, maskMove118), (EN.Certificate.SharedKeys.v12034, maskMove119), (EN.Certificate.SharedKeys.v12153, maskMove120), (EN.Certificate.SharedKeys.v09896, maskMove3), (EN.Certificate.SharedKeys.v12661, maskMove4), (EN.Certificate.SharedKeys.v11039, maskMove7), (EN.Certificate.SharedKeys.v13430, maskMove8), (EN.Certificate.SharedKeys.v13476, maskMove11), (EN.Certificate.SharedKeys.v13679, maskMove12), (EN.Certificate.SharedKeys.v13982, maskMove15), (EN.Certificate.SharedKeys.v14258, maskMove16)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-228089) 67108864, #[(⟨5, 187, 0, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02084, maskMove0), (EN.Certificate.SharedKeys.v04576, maskMove121), (EN.Certificate.SharedKeys.v06429, maskMove114), (EN.Certificate.SharedKeys.v06477, maskMove122), (EN.Certificate.SharedKeys.v08933, maskMove116), (EN.Certificate.SharedKeys.v06679, maskMove123), (EN.Certificate.SharedKeys.v09195, maskMove118), (EN.Certificate.SharedKeys.v09233, maskMove124), (EN.Certificate.SharedKeys.v12153, maskMove120), (EN.Certificate.SharedKeys.v12345, maskMove2), (EN.Certificate.SharedKeys.v12661, maskMove4), (EN.Certificate.SharedKeys.v12681, maskMove6), (EN.Certificate.SharedKeys.v13430, maskMove8), (EN.Certificate.SharedKeys.v12890, maskMove10), (EN.Certificate.SharedKeys.v13679, maskMove12), (EN.Certificate.SharedKeys.v13731, maskMove14), (EN.Certificate.SharedKeys.v14258, maskMove16)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-34103) 16777216, #[(⟨5, 187, 0, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 3, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 695, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02078, maskMove0), (EN.Certificate.SharedKeys.v05378, maskMove125), (EN.Certificate.SharedKeys.v06477, maskMove122), (EN.Certificate.SharedKeys.v07527, maskMove115), (EN.Certificate.SharedKeys.v08933, maskMove116), (EN.Certificate.SharedKeys.v08722, maskMove126), (EN.Certificate.SharedKeys.v09233, maskMove124), (EN.Certificate.SharedKeys.v12034, maskMove119), (EN.Certificate.SharedKeys.v12153, maskMove120), (EN.Certificate.SharedKeys.v10000, maskMove5), (EN.Certificate.SharedKeys.v12681, maskMove6), (EN.Certificate.SharedKeys.v11039, maskMove7), (EN.Certificate.SharedKeys.v13430, maskMove8), (EN.Certificate.SharedKeys.v13528, maskMove13), (EN.Certificate.SharedKeys.v13731, maskMove14), (EN.Certificate.SharedKeys.v13982, maskMove15), (EN.Certificate.SharedKeys.v14258, maskMove16)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (191481) 67108864, #[(⟨5, 187, 0, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 758, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02077, maskMove0), (EN.Certificate.SharedKeys.v05838, maskMove127), (EN.Certificate.SharedKeys.v06679, maskMove123), (EN.Certificate.SharedKeys.v08675, maskMove117), (EN.Certificate.SharedKeys.v09195, maskMove118), (EN.Certificate.SharedKeys.v08722, maskMove126), (EN.Certificate.SharedKeys.v09233, maskMove124), (EN.Certificate.SharedKeys.v12034, maskMove119), (EN.Certificate.SharedKeys.v12153, maskMove120), (EN.Certificate.SharedKeys.v12762, maskMove9), (EN.Certificate.SharedKeys.v12890, maskMove10), (EN.Certificate.SharedKeys.v13476, maskMove11), (EN.Certificate.SharedKeys.v13679, maskMove12), (EN.Certificate.SharedKeys.v13528, maskMove13), (EN.Certificate.SharedKeys.v13731, maskMove14), (EN.Certificate.SharedKeys.v13982, maskMove15), (EN.Certificate.SharedKeys.v14258, maskMove16)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05312
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05328

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 3
  source := 187
  destination := 187
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 4
  source := 17003
  destination := 1780
  witness := ⟨#[3, 1, 2, 4, 0, 5], #[4, 1, 2, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 17019
  destination := 5911
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 4
  source := 17259
  destination := 1885
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 4
  source := 17275
  destination := 5943
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 4
  source := 19051
  destination := 1885
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 19067
  destination := 5943
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 4
  source := 19307
  destination := 2013
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 4
  source := 19323
  destination := 6007
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 4
  source := 25195
  destination := 5948
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 25211
  destination := 5949
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 25451
  destination := 6010
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 25467
  destination := 6011
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 4
  source := 27243
  destination := 6010
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 27259
  destination := 6011
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 4
  source := 27499
  destination := 6014
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 27515
  destination := 6015
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 4
  source := 695
  destination := 695
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 2423
  destination := 2423
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 3447
  destination := 2927
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 18807
  destination := 2939
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 19831
  destination := 6895
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 133495
  destination := 6831
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 134519
  destination := 7087
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 149879
  destination := 39535
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 150903
  destination := 39663
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 526711
  destination := 6845
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 527735
  destination := 39543
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 543095
  destination := 7101
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 544119
  destination := 39671
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 657783
  destination := 43823
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 658807
  destination := 43887
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 674167
  destination := 43895
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 675191
  destination := 44015
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 1050999
  destination := 41955
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 1052023
  destination := 41959
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 1067383
  destination := 42223
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 1068407
  destination := 44007
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 1182071
  destination := 44009
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 1183095
  destination := 44011
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 1198455
  destination := 44463
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1199479
  destination := 44527
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1575287
  destination := 44343
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1576311
  destination := 44471
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1591671
  destination := 44407
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1592695
  destination := 44535
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1706359
  destination := 44537
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1707383
  destination := 44539
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1722743
  destination := 44541
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1723767
  destination := 44543
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 3415
  destination := 2547
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 19799
  destination := 6891
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 134487
  destination := 6893
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 150871
  destination := 39659
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 527703
  destination := 39539
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 544087
  destination := 39667
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 658775
  destination := 43885
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 675159
  destination := 44014
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1051991
  destination := 39542
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1068375
  destination := 43879
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1183063
  destination := 43893
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1199447
  destination := 44526
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1576279
  destination := 44470
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1592663
  destination := 44534
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 1707351
  destination := 44538
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 1723735
  destination := 44542
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 18775
  destination := 2923
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 149847
  destination := 39527
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 543063
  destination := 7093
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 674135
  destination := 43894
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1067351
  destination := 42219
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1198423
  destination := 44462
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1591639
  destination := 44406
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1722711
  destination := 44540
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 133463
  destination := 6823
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 657751
  destination := 43821
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1182039
  destination := 43889
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1706327
  destination := 44536
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 526679
  destination := 6830
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1575255
  destination := 44342
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1050967
  destination := 39526
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 3
  source := 119
  destination := 63
  witness := ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 3
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 3
  source := 375
  destination := 223
  witness := ⟨#[2, 0, 1, 3, 4], #[1, 2, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 3
  source := 383
  destination := 255
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 3
  source := 631
  destination := 223
  witness := ⟨#[2, 0, 3, 1, 4], #[1, 3, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 3
  source := 639
  destination := 255
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 3
  source := 887
  destination := 495
  witness := ⟨#[3, 0, 2, 1, 4], #[1, 3, 2, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 3
  source := 895
  destination := 511
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 3
  source := 567
  destination := 187
  witness := ⟨#[2, 1, 3, 0, 4], #[3, 1, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 3
  source := 575
  destination := 223
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 3
  source := 823
  destination := 254
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 3
  source := 831
  destination := 495
  witness := ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 3
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 3
  source := 319
  destination := 223
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 3
  source := 311
  destination := 187
  witness := ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 875
  destination := 695
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 891
  destination := 763
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 4
  source := 2923
  destination := 955
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 4
  source := 2939
  destination := 1783
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 4
  source := 9067
  destination := 1781
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 4
  source := 9083
  destination := 1789
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 4
  source := 11115
  destination := 5875
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 4
  source := 11131
  destination := 5879
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 4
  source := 17275
  destination := 5943
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 4
  source := 19323
  destination := 6007
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 4
  source := 635
  destination := 635
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 4
  source := 2683
  destination := 763
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 4
  source := 8827
  destination := 766
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 4
  source := 10875
  destination := 1789
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 4
  source := 2667
  destination := 695
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 4
  source := 10859
  destination := 1781
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 4
  source := 8811
  destination := 758
  witness := ⟨#[1, 3, 2, 0, 4, 5], #[3, 0, 2, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 4
  source := 25195
  destination := 5948
  witness := ⟨#[2, 4, 3, 0, 1, 5], #[3, 4, 0, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-466267) 16777216, #[(⟨5, 187, 0, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 1780, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02076, maskMove0), (EN.Certificate.SharedKeys.v08561, maskMove1), (EN.Certificate.SharedKeys.v12345, maskMove2), (EN.Certificate.SharedKeys.v09896, maskMove3), (EN.Certificate.SharedKeys.v12661, maskMove4), (EN.Certificate.SharedKeys.v10000, maskMove5), (EN.Certificate.SharedKeys.v12681, maskMove6), (EN.Certificate.SharedKeys.v11039, maskMove7), (EN.Certificate.SharedKeys.v13430, maskMove8), (EN.Certificate.SharedKeys.v12762, maskMove9), (EN.Certificate.SharedKeys.v12890, maskMove10), (EN.Certificate.SharedKeys.v13476, maskMove11), (EN.Certificate.SharedKeys.v13679, maskMove12), (EN.Certificate.SharedKeys.v13528, maskMove13), (EN.Certificate.SharedKeys.v13731, maskMove14), (EN.Certificate.SharedKeys.v13982, maskMove15), (EN.Certificate.SharedKeys.v14258, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-1629621) 33554432, #[(⟨6, 695, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05254, maskMove17), (EN.Certificate.SharedKeys.v16309, maskMove18), (EN.Certificate.SharedKeys.v16976, maskMove19), (EN.Certificate.SharedKeys.v17092, maskMove20), (EN.Certificate.SharedKeys.v18564, maskMove21), (EN.Certificate.SharedKeys.v18161, maskMove22), (EN.Certificate.SharedKeys.v18891, maskMove23), (EN.Certificate.SharedKeys.v21994, maskMove24), (EN.Certificate.SharedKeys.v22617, maskMove25), (EN.Certificate.SharedKeys.v18313, maskMove26), (EN.Certificate.SharedKeys.v22288, maskMove27), (EN.Certificate.SharedKeys.v19239, maskMove28), (EN.Certificate.SharedKeys.v22859, maskMove29), (EN.Certificate.SharedKeys.v25701, maskMove30), (EN.Certificate.SharedKeys.v25927, maskMove31), (EN.Certificate.SharedKeys.v26245, maskMove32), (EN.Certificate.SharedKeys.v26926, maskMove33), (EN.Certificate.SharedKeys.v24177, maskMove34), (EN.Certificate.SharedKeys.v24239, maskMove35), (EN.Certificate.SharedKeys.v24818, maskMove36), (EN.Certificate.SharedKeys.v26461, maskMove37), (EN.Certificate.SharedKeys.v26544, maskMove38), (EN.Certificate.SharedKeys.v26655, maskMove39), (EN.Certificate.SharedKeys.v28209, maskMove40), (EN.Certificate.SharedKeys.v28974, maskMove41), (EN.Certificate.SharedKeys.v27581, maskMove42), (EN.Certificate.SharedKeys.v28396, maskMove43), (EN.Certificate.SharedKeys.v27897, maskMove44), (EN.Certificate.SharedKeys.v29065, maskMove45), (EN.Certificate.SharedKeys.v29180, maskMove46), (EN.Certificate.SharedKeys.v29324, maskMove47), (EN.Certificate.SharedKeys.v29468, maskMove48), (EN.Certificate.SharedKeys.v29637, maskMove49)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (1520917) 67108864, #[(⟨6, 695, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05253, maskMove17), (EN.Certificate.SharedKeys.v16439, maskMove50), (EN.Certificate.SharedKeys.v16976, maskMove19), (EN.Certificate.SharedKeys.v18409, maskMove51), (EN.Certificate.SharedKeys.v18564, maskMove21), (EN.Certificate.SharedKeys.v18470, maskMove52), (EN.Certificate.SharedKeys.v18891, maskMove23), (EN.Certificate.SharedKeys.v22550, maskMove53), (EN.Certificate.SharedKeys.v22617, maskMove25), (EN.Certificate.SharedKeys.v22121, maskMove54), (EN.Certificate.SharedKeys.v22288, maskMove27), (EN.Certificate.SharedKeys.v22771, maskMove55), (EN.Certificate.SharedKeys.v22859, maskMove29), (EN.Certificate.SharedKeys.v25871, maskMove56), (EN.Certificate.SharedKeys.v25927, maskMove31), (EN.Certificate.SharedKeys.v26848, maskMove57), (EN.Certificate.SharedKeys.v26926, maskMove33), (EN.Certificate.SharedKeys.v22229, maskMove58), (EN.Certificate.SharedKeys.v24239, maskMove35), (EN.Certificate.SharedKeys.v25786, maskMove59), (EN.Certificate.SharedKeys.v26461, maskMove37), (EN.Certificate.SharedKeys.v26109, maskMove60), (EN.Certificate.SharedKeys.v26655, maskMove39), (EN.Certificate.SharedKeys.v28928, maskMove61), (EN.Certificate.SharedKeys.v28974, maskMove41), (EN.Certificate.SharedKeys.v28330, maskMove62), (EN.Certificate.SharedKeys.v28396, maskMove43), (EN.Certificate.SharedKeys.v29022, maskMove63), (EN.Certificate.SharedKeys.v29065, maskMove45), (EN.Certificate.SharedKeys.v29246, maskMove64), (EN.Certificate.SharedKeys.v29324, maskMove47), (EN.Certificate.SharedKeys.v29546, maskMove65), (EN.Certificate.SharedKeys.v29637, maskMove49)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-1228423) 33554432, #[(⟨6, 695, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 0, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2923, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05252, maskMove17), (EN.Certificate.SharedKeys.v16886, maskMove66), (EN.Certificate.SharedKeys.v17092, maskMove20), (EN.Certificate.SharedKeys.v18409, maskMove51), (EN.Certificate.SharedKeys.v18564, maskMove21), (EN.Certificate.SharedKeys.v21863, maskMove67), (EN.Certificate.SharedKeys.v21994, maskMove24), (EN.Certificate.SharedKeys.v22550, maskMove53), (EN.Certificate.SharedKeys.v22617, maskMove25), (EN.Certificate.SharedKeys.v19068, maskMove68), (EN.Certificate.SharedKeys.v19239, maskMove28), (EN.Certificate.SharedKeys.v22771, maskMove55), (EN.Certificate.SharedKeys.v22859, maskMove29), (EN.Certificate.SharedKeys.v26179, maskMove69), (EN.Certificate.SharedKeys.v26245, maskMove32), (EN.Certificate.SharedKeys.v26848, maskMove57), (EN.Certificate.SharedKeys.v26926, maskMove33), (EN.Certificate.SharedKeys.v24660, maskMove70), (EN.Certificate.SharedKeys.v24818, maskMove36), (EN.Certificate.SharedKeys.v25786, maskMove59), (EN.Certificate.SharedKeys.v26461, maskMove37), (EN.Certificate.SharedKeys.v28143, maskMove71), (EN.Certificate.SharedKeys.v28209, maskMove40), (EN.Certificate.SharedKeys.v28928, maskMove61), (EN.Certificate.SharedKeys.v28974, maskMove41), (EN.Certificate.SharedKeys.v27831, maskMove72), (EN.Certificate.SharedKeys.v27897, maskMove44), (EN.Certificate.SharedKeys.v29022, maskMove63), (EN.Certificate.SharedKeys.v29065, maskMove45), (EN.Certificate.SharedKeys.v29390, maskMove73), (EN.Certificate.SharedKeys.v29468, maskMove48), (EN.Certificate.SharedKeys.v29546, maskMove65), (EN.Certificate.SharedKeys.v29637, maskMove49)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-1090339) 33554432, #[(⟨6, 695, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6823, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05251, maskMove17), (EN.Certificate.SharedKeys.v17947, maskMove74), (EN.Certificate.SharedKeys.v18161, maskMove22), (EN.Certificate.SharedKeys.v18470, maskMove52), (EN.Certificate.SharedKeys.v18891, maskMove23), (EN.Certificate.SharedKeys.v21863, maskMove67), (EN.Certificate.SharedKeys.v21994, maskMove24), (EN.Certificate.SharedKeys.v22550, maskMove53), (EN.Certificate.SharedKeys.v22617, maskMove25), (EN.Certificate.SharedKeys.v25673, maskMove75), (EN.Certificate.SharedKeys.v25701, maskMove30), (EN.Certificate.SharedKeys.v25871, maskMove56), (EN.Certificate.SharedKeys.v25927, maskMove31), (EN.Certificate.SharedKeys.v26179, maskMove69), (EN.Certificate.SharedKeys.v26245, maskMove32), (EN.Certificate.SharedKeys.v26848, maskMove57), (EN.Certificate.SharedKeys.v26926, maskMove33), (EN.Certificate.SharedKeys.v25984, maskMove76), (EN.Certificate.SharedKeys.v26544, maskMove38), (EN.Certificate.SharedKeys.v26109, maskMove60), (EN.Certificate.SharedKeys.v26655, maskMove39), (EN.Certificate.SharedKeys.v28143, maskMove71), (EN.Certificate.SharedKeys.v28209, maskMove40), (EN.Certificate.SharedKeys.v28928, maskMove61), (EN.Certificate.SharedKeys.v28974, maskMove41), (EN.Certificate.SharedKeys.v29114, maskMove77), (EN.Certificate.SharedKeys.v29180, maskMove46), (EN.Certificate.SharedKeys.v29246, maskMove64), (EN.Certificate.SharedKeys.v29324, maskMove47), (EN.Certificate.SharedKeys.v29390, maskMove73), (EN.Certificate.SharedKeys.v29468, maskMove48), (EN.Certificate.SharedKeys.v29546, maskMove65), (EN.Certificate.SharedKeys.v29637, maskMove49)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-6450615) 67108864, #[(⟨6, 695, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6830, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05250, maskMove17), (EN.Certificate.SharedKeys.v18130, maskMove78), (EN.Certificate.SharedKeys.v18313, maskMove26), (EN.Certificate.SharedKeys.v22121, maskMove54), (EN.Certificate.SharedKeys.v22288, maskMove27), (EN.Certificate.SharedKeys.v19068, maskMove68), (EN.Certificate.SharedKeys.v19239, maskMove28), (EN.Certificate.SharedKeys.v22771, maskMove55), (EN.Certificate.SharedKeys.v22859, maskMove29), (EN.Certificate.SharedKeys.v25673, maskMove75), (EN.Certificate.SharedKeys.v25701, maskMove30), (EN.Certificate.SharedKeys.v25871, maskMove56), (EN.Certificate.SharedKeys.v25927, maskMove31), (EN.Certificate.SharedKeys.v26179, maskMove69), (EN.Certificate.SharedKeys.v26245, maskMove32), (EN.Certificate.SharedKeys.v26848, maskMove57), (EN.Certificate.SharedKeys.v26926, maskMove33), (EN.Certificate.SharedKeys.v27526, maskMove79), (EN.Certificate.SharedKeys.v27581, maskMove42), (EN.Certificate.SharedKeys.v28330, maskMove62), (EN.Certificate.SharedKeys.v28396, maskMove43), (EN.Certificate.SharedKeys.v27831, maskMove72), (EN.Certificate.SharedKeys.v27897, maskMove44), (EN.Certificate.SharedKeys.v29022, maskMove63), (EN.Certificate.SharedKeys.v29065, maskMove45), (EN.Certificate.SharedKeys.v29114, maskMove77), (EN.Certificate.SharedKeys.v29180, maskMove46), (EN.Certificate.SharedKeys.v29246, maskMove64), (EN.Certificate.SharedKeys.v29324, maskMove47), (EN.Certificate.SharedKeys.v29390, maskMove73), (EN.Certificate.SharedKeys.v29468, maskMove48), (EN.Certificate.SharedKeys.v29546, maskMove65), (EN.Certificate.SharedKeys.v29637, maskMove49)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (3505) 8388608, #[(⟨6, 695, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39526, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05249, maskMove17), (EN.Certificate.SharedKeys.v21824, maskMove80), (EN.Certificate.SharedKeys.v24177, maskMove34), (EN.Certificate.SharedKeys.v22229, maskMove58), (EN.Certificate.SharedKeys.v24239, maskMove35), (EN.Certificate.SharedKeys.v24660, maskMove70), (EN.Certificate.SharedKeys.v24818, maskMove36), (EN.Certificate.SharedKeys.v25786, maskMove59), (EN.Certificate.SharedKeys.v26461, maskMove37), (EN.Certificate.SharedKeys.v25984, maskMove76), (EN.Certificate.SharedKeys.v26544, maskMove38), (EN.Certificate.SharedKeys.v26109, maskMove60), (EN.Certificate.SharedKeys.v26655, maskMove39), (EN.Certificate.SharedKeys.v28143, maskMove71), (EN.Certificate.SharedKeys.v28209, maskMove40), (EN.Certificate.SharedKeys.v28928, maskMove61), (EN.Certificate.SharedKeys.v28974, maskMove41), (EN.Certificate.SharedKeys.v27526, maskMove79), (EN.Certificate.SharedKeys.v27581, maskMove42), (EN.Certificate.SharedKeys.v28330, maskMove62), (EN.Certificate.SharedKeys.v28396, maskMove43), (EN.Certificate.SharedKeys.v27831, maskMove72), (EN.Certificate.SharedKeys.v27897, maskMove44), (EN.Certificate.SharedKeys.v29022, maskMove63), (EN.Certificate.SharedKeys.v29065, maskMove45), (EN.Certificate.SharedKeys.v29114, maskMove77), (EN.Certificate.SharedKeys.v29180, maskMove46), (EN.Certificate.SharedKeys.v29246, maskMove64), (EN.Certificate.SharedKeys.v29324, maskMove47), (EN.Certificate.SharedKeys.v29390, maskMove73), (EN.Certificate.SharedKeys.v29468, maskMove48), (EN.Certificate.SharedKeys.v29546, maskMove65), (EN.Certificate.SharedKeys.v29637, maskMove49)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (1, 3), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-586447) 67108864, #[(⟨4, 31, 1, 4, #[0, 1, 0, 1]⟩, 1), (⟨4, 31, 1, 4, #[0, 2, 0, 1]⟩, -1), (⟨5, 63, 1, 5, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 6, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 2, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 6, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 511, 2, 6, #[0, 1, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00671, maskMove81), (EN.Certificate.SharedKeys.v01617, maskMove82), (EN.Certificate.SharedKeys.v01828, maskMove83), (EN.Certificate.SharedKeys.v02975, maskMove84), (EN.Certificate.SharedKeys.v03433, maskMove85), (EN.Certificate.SharedKeys.v02922, maskMove86), (EN.Certificate.SharedKeys.v03440, maskMove87), (EN.Certificate.SharedKeys.v03601, maskMove88), (EN.Certificate.SharedKeys.v03754, maskMove89)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (1, 3), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-561071) 33554432, #[(⟨4, 31, 1, 4, #[0, 1, 0, 1]⟩, 1), (⟨4, 31, 1, 4, #[0, 1, 0, 2]⟩, -1), (⟨5, 187, 0, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 6, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 511, 2, 6, #[0, 1, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00666, maskMove81), (EN.Certificate.SharedKeys.v02147, maskMove90), (EN.Certificate.SharedKeys.v02971, maskMove91), (EN.Certificate.SharedKeys.v02922, maskMove86), (EN.Certificate.SharedKeys.v03440, maskMove87), (EN.Certificate.SharedKeys.v03172, maskMove92), (EN.Certificate.SharedKeys.v03590, maskMove93), (EN.Certificate.SharedKeys.v03601, maskMove88), (EN.Certificate.SharedKeys.v03754, maskMove89)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (1, 3), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-356983) 67108864, #[(⟨4, 31, 1, 4, #[0, 1, 0, 1]⟩, 1), (⟨4, 31, 1, 4, #[1, 1, 0, 1]⟩, -1), (⟨5, 63, 1, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 127, 1, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 223, 2, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 6, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 255, 1, 6, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 495, 0, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 511, 2, 6, #[0, 1, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00675, maskMove81), (EN.Certificate.SharedKeys.v01611, maskMove94), (EN.Certificate.SharedKeys.v01828, maskMove83), (EN.Certificate.SharedKeys.v02911, maskMove95), (EN.Certificate.SharedKeys.v03433, maskMove85), (EN.Certificate.SharedKeys.v02971, maskMove91), (EN.Certificate.SharedKeys.v03440, maskMove87), (EN.Certificate.SharedKeys.v03590, maskMove93), (EN.Certificate.SharedKeys.v03754, maskMove89)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (1, 3), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (433351) 33554432, #[(⟨4, 31, 1, 4, #[0, 1, 0, 1]⟩, 1), (⟨4, 31, 1, 4, #[0, 1, 1, 1]⟩, -1), (⟨5, 187, 0, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 223, 2, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 255, 1, 6, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 495, 0, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 511, 2, 6, #[0, 1, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00668, maskMove81), (EN.Certificate.SharedKeys.v02136, maskMove96), (EN.Certificate.SharedKeys.v02911, maskMove95), (EN.Certificate.SharedKeys.v02975, maskMove84), (EN.Certificate.SharedKeys.v03433, maskMove85), (EN.Certificate.SharedKeys.v03172, maskMove92), (EN.Certificate.SharedKeys.v03590, maskMove93), (EN.Certificate.SharedKeys.v03601, maskMove88), (EN.Certificate.SharedKeys.v03754, maskMove89)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-4702843) 67108864, #[(⟨5, 187, 0, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02142, maskMove0), (EN.Certificate.SharedKeys.v05261, maskMove97), (EN.Certificate.SharedKeys.v06457, maskMove98), (EN.Certificate.SharedKeys.v07521, maskMove99), (EN.Certificate.SharedKeys.v08968, maskMove100), (EN.Certificate.SharedKeys.v08703, maskMove101), (EN.Certificate.SharedKeys.v09215, maskMove102), (EN.Certificate.SharedKeys.v12054, maskMove103), (EN.Certificate.SharedKeys.v12179, maskMove104), (EN.Certificate.SharedKeys.v09889, maskMove3), (EN.Certificate.SharedKeys.v12670, maskMove105), (EN.Certificate.SharedKeys.v11032, maskMove7), (EN.Certificate.SharedKeys.v13442, maskMove106), (EN.Certificate.SharedKeys.v13516, maskMove11), (EN.Certificate.SharedKeys.v13719, maskMove12), (EN.Certificate.SharedKeys.v14003, maskMove15), (EN.Certificate.SharedKeys.v14279, maskMove16)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-1529365) 33554432, #[(⟨5, 187, 0, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02147, maskMove0), (EN.Certificate.SharedKeys.v04594, maskMove107), (EN.Certificate.SharedKeys.v06457, maskMove98), (EN.Certificate.SharedKeys.v06491, maskMove108), (EN.Certificate.SharedKeys.v08968, maskMove100), (EN.Certificate.SharedKeys.v06693, maskMove109), (EN.Certificate.SharedKeys.v09215, maskMove102), (EN.Certificate.SharedKeys.v09240, maskMove110), (EN.Certificate.SharedKeys.v12179, maskMove104), (EN.Certificate.SharedKeys.v12405, maskMove2), (EN.Certificate.SharedKeys.v12670, maskMove105), (EN.Certificate.SharedKeys.v12699, maskMove6), (EN.Certificate.SharedKeys.v13442, maskMove106), (EN.Certificate.SharedKeys.v12918, maskMove10), (EN.Certificate.SharedKeys.v13719, maskMove12), (EN.Certificate.SharedKeys.v13750, maskMove14), (EN.Certificate.SharedKeys.v14279, maskMove16)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-3400217) 67108864, #[(⟨5, 187, 0, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 7, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 695, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 5, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02141, maskMove0), (EN.Certificate.SharedKeys.v05322, maskMove111), (EN.Certificate.SharedKeys.v06491, maskMove108), (EN.Certificate.SharedKeys.v07521, maskMove99), (EN.Certificate.SharedKeys.v08968, maskMove100), (EN.Certificate.SharedKeys.v08729, maskMove112), (EN.Certificate.SharedKeys.v09240, maskMove110), (EN.Certificate.SharedKeys.v12054, maskMove103), (EN.Certificate.SharedKeys.v12179, maskMove104), (EN.Certificate.SharedKeys.v09958, maskMove5), (EN.Certificate.SharedKeys.v12699, maskMove6), (EN.Certificate.SharedKeys.v11032, maskMove7), (EN.Certificate.SharedKeys.v13442, maskMove106), (EN.Certificate.SharedKeys.v13547, maskMove13), (EN.Certificate.SharedKeys.v13750, maskMove14), (EN.Certificate.SharedKeys.v14003, maskMove15), (EN.Certificate.SharedKeys.v14279, maskMove16)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-3290301) 67108864, #[(⟨5, 187, 0, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 758, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 5, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02140, maskMove0), (EN.Certificate.SharedKeys.v05848, maskMove113), (EN.Certificate.SharedKeys.v06693, maskMove109), (EN.Certificate.SharedKeys.v08703, maskMove101), (EN.Certificate.SharedKeys.v09215, maskMove102), (EN.Certificate.SharedKeys.v08729, maskMove112), (EN.Certificate.SharedKeys.v09240, maskMove110), (EN.Certificate.SharedKeys.v12054, maskMove103), (EN.Certificate.SharedKeys.v12179, maskMove104), (EN.Certificate.SharedKeys.v12787, maskMove114), (EN.Certificate.SharedKeys.v12918, maskMove10), (EN.Certificate.SharedKeys.v13516, maskMove11), (EN.Certificate.SharedKeys.v13719, maskMove12), (EN.Certificate.SharedKeys.v13547, maskMove13), (EN.Certificate.SharedKeys.v13750, maskMove14), (EN.Certificate.SharedKeys.v14003, maskMove15), (EN.Certificate.SharedKeys.v14279, maskMove16)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-3215793) 33554432, #[(⟨5, 187, 0, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 7, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 1780, 6, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 5, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02139, maskMove0), (EN.Certificate.SharedKeys.v08641, maskMove1), (EN.Certificate.SharedKeys.v12405, maskMove2), (EN.Certificate.SharedKeys.v09889, maskMove3), (EN.Certificate.SharedKeys.v12670, maskMove105), (EN.Certificate.SharedKeys.v09958, maskMove5), (EN.Certificate.SharedKeys.v12699, maskMove6), (EN.Certificate.SharedKeys.v11032, maskMove7), (EN.Certificate.SharedKeys.v13442, maskMove106), (EN.Certificate.SharedKeys.v12787, maskMove114), (EN.Certificate.SharedKeys.v12918, maskMove10), (EN.Certificate.SharedKeys.v13516, maskMove11), (EN.Certificate.SharedKeys.v13719, maskMove12), (EN.Certificate.SharedKeys.v13547, maskMove13), (EN.Certificate.SharedKeys.v13750, maskMove14), (EN.Certificate.SharedKeys.v14003, maskMove15), (EN.Certificate.SharedKeys.v14279, maskMove16)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05328
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05344

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 3
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 4
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 383
  destination := 255
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 4
  source := 2175
  destination := 703
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 4
  source := 2431
  destination := 767
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 4
  source := 8319
  destination := 703
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 8575
  destination := 767
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 4
  source := 10367
  destination := 1759
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 4
  source := 10623
  destination := 1791
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 4
  source := 16511
  destination := 927
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 16767
  destination := 959
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 18559
  destination := 1887
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 18815
  destination := 1919
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 4
  source := 24703
  destination := 1887
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 24959
  destination := 1919
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 4
  source := 26751
  destination := 2015
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 27007
  destination := 2047
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 4
  source := 2159
  destination := 695
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 2415
  destination := 763
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 10351
  destination := 1751
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 10607
  destination := 1789
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 18543
  destination := 1885
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 18799
  destination := 1917
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 26735
  destination := 2014
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 26991
  destination := 2046
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 367
  destination := 247
  witness := ⟨#[1, 0, 3, 2, 4, 5], #[1, 0, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 8559
  destination := 763
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 16751
  destination := 957
  witness := ⟨#[1, 0, 5, 4, 2, 3], #[1, 0, 4, 5, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 24943
  destination := 1917
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 8303
  destination := 695
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 24687
  destination := 1885
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 4
  source := 16495
  destination := 923
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 4
  source := 695
  destination := 695
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 2423
  destination := 2423
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 3447
  destination := 2927
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 18807
  destination := 2939
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 19831
  destination := 6895
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 133495
  destination := 6831
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 134519
  destination := 7087
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 149879
  destination := 39535
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 150903
  destination := 39663
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 526711
  destination := 6845
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 527735
  destination := 39543
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 543095
  destination := 7101
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 544119
  destination := 39671
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 657783
  destination := 43823
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 658807
  destination := 43887
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 674167
  destination := 43895
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 675191
  destination := 44015
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1050999
  destination := 41955
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1052023
  destination := 41959
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1067383
  destination := 42223
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1068407
  destination := 44007
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1182071
  destination := 44009
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1183095
  destination := 44011
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1198455
  destination := 44463
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1199479
  destination := 44527
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1575287
  destination := 44343
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1576311
  destination := 44471
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1591671
  destination := 44407
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1592695
  destination := 44535
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1706359
  destination := 44537
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1707383
  destination := 44539
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1722743
  destination := 44541
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 1723767
  destination := 44543
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 3415
  destination := 2547
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 19799
  destination := 6891
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 134487
  destination := 6893
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 150871
  destination := 39659
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 527703
  destination := 39539
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 544087
  destination := 39667
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 658775
  destination := 43885
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 675159
  destination := 44014
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1051991
  destination := 39542
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1068375
  destination := 43879
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1183063
  destination := 43893
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1199447
  destination := 44526
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1576279
  destination := 44470
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1592663
  destination := 44534
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1707351
  destination := 44538
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1723735
  destination := 44542
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 18775
  destination := 2923
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 149847
  destination := 39527
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 543063
  destination := 7093
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 674135
  destination := 43894
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1067351
  destination := 42219
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 1198423
  destination := 44462
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1591639
  destination := 44406
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1722711
  destination := 44540
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 133463
  destination := 6823
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 657751
  destination := 43821
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 1182039
  destination := 43889
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 1706327
  destination := 44536
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 526679
  destination := 6830
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 1575255
  destination := 44342
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 1050967
  destination := 39526
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 3
  source := 119
  destination := 63
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 3
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 3
  source := 375
  destination := 223
  witness := ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 3
  source := 383
  destination := 255
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 3
  source := 631
  destination := 223
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 3
  source := 639
  destination := 255
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 3
  source := 887
  destination := 495
  witness := ⟨#[1, 0, 3, 4, 2], #[1, 0, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 3
  source := 895
  destination := 511
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 3
  source := 567
  destination := 187
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 3
  source := 575
  destination := 223
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 3
  source := 823
  destination := 254
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 3
  source := 831
  destination := 495
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 3
  source := 319
  destination := 223
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 3
  source := 311
  destination := 187
  witness := ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 3
  source := 187
  destination := 187
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 4
  source := 2667
  destination := 695
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 4
  source := 2683
  destination := 763
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 4
  source := 2923
  destination := 955
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove115 : CheckedMaskMove where
  level := 4
  source := 2939
  destination := 1783
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove116 : CheckedMaskMove where
  level := 4
  source := 10859
  destination := 1781
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove117 : CheckedMaskMove where
  level := 4
  source := 10875
  destination := 1789
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove118 : CheckedMaskMove where
  level := 4
  source := 11115
  destination := 5875
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove119 : CheckedMaskMove where
  level := 4
  source := 11131
  destination := 5879
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove120 : CheckedMaskMove where
  level := 4
  source := 19051
  destination := 1885
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove121 : CheckedMaskMove where
  level := 4
  source := 19067
  destination := 5943
  witness := ⟨#[2, 1, 0, 5, 4, 3], #[2, 1, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove122 : CheckedMaskMove where
  level := 4
  source := 19307
  destination := 2013
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove123 : CheckedMaskMove where
  level := 4
  source := 19323
  destination := 6007
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove124 : CheckedMaskMove where
  level := 4
  source := 27243
  destination := 6010
  witness := ⟨#[1, 3, 2, 4, 5, 0], #[5, 0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove125 : CheckedMaskMove where
  level := 4
  source := 27259
  destination := 6011
  witness := ⟨#[1, 3, 2, 4, 5, 0], #[5, 0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove126 : CheckedMaskMove where
  level := 4
  source := 27499
  destination := 6014
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove127 : CheckedMaskMove where
  level := 4
  source := 27515
  destination := 6015
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-1735447) 33554432, #[(⟨5, 63, 1, 5, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 63, 1, 5, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 127, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1759, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1791, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 927, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01617, maskMove0), (EN.Certificate.SharedKeys.v04177, maskMove1), (EN.Certificate.SharedKeys.v04422, maskMove2), (EN.Certificate.SharedKeys.v05738, maskMove3), (EN.Certificate.SharedKeys.v06900, maskMove4), (EN.Certificate.SharedKeys.v05762, maskMove5), (EN.Certificate.SharedKeys.v06924, maskMove6), (EN.Certificate.SharedKeys.v08512, maskMove7), (EN.Certificate.SharedKeys.v09435, maskMove8), (EN.Certificate.SharedKeys.v07375, maskMove9), (EN.Certificate.SharedKeys.v08010, maskMove10), (EN.Certificate.SharedKeys.v10134, maskMove11), (EN.Certificate.SharedKeys.v10821, maskMove12), (EN.Certificate.SharedKeys.v10166, maskMove13), (EN.Certificate.SharedKeys.v10860, maskMove14), (EN.Certificate.SharedKeys.v11391, maskMove15), (EN.Certificate.SharedKeys.v11728, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-5027461) 67108864, #[(⟨5, 63, 1, 5, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 63, 1, 5, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 695, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2046, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01608, maskMove0), (EN.Certificate.SharedKeys.v05260, maskMove17), (EN.Certificate.SharedKeys.v05738, maskMove3), (EN.Certificate.SharedKeys.v06498, maskMove18), (EN.Certificate.SharedKeys.v06900, maskMove4), (EN.Certificate.SharedKeys.v08383, maskMove19), (EN.Certificate.SharedKeys.v08512, maskMove7), (EN.Certificate.SharedKeys.v09254, maskMove20), (EN.Certificate.SharedKeys.v09435, maskMove8), (EN.Certificate.SharedKeys.v09886, maskMove21), (EN.Certificate.SharedKeys.v10134, maskMove11), (EN.Certificate.SharedKeys.v10512, maskMove22), (EN.Certificate.SharedKeys.v10821, maskMove12), (EN.Certificate.SharedKeys.v11166, maskMove23), (EN.Certificate.SharedKeys.v11391, maskMove15), (EN.Certificate.SharedKeys.v11573, maskMove24), (EN.Certificate.SharedKeys.v11728, maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-201917) 33554432, #[(⟨5, 63, 1, 5, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 63, 1, 5, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 247, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 255, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01612, maskMove0), (EN.Certificate.SharedKeys.v04299, maskMove25), (EN.Certificate.SharedKeys.v04422, maskMove2), (EN.Certificate.SharedKeys.v06498, maskMove18), (EN.Certificate.SharedKeys.v06900, maskMove4), (EN.Certificate.SharedKeys.v06524, maskMove26), (EN.Certificate.SharedKeys.v06924, maskMove6), (EN.Certificate.SharedKeys.v09254, maskMove20), (EN.Certificate.SharedKeys.v09435, maskMove8), (EN.Certificate.SharedKeys.v07697, maskMove27), (EN.Certificate.SharedKeys.v08010, maskMove10), (EN.Certificate.SharedKeys.v10512, maskMove22), (EN.Certificate.SharedKeys.v10821, maskMove12), (EN.Certificate.SharedKeys.v10594, maskMove28), (EN.Certificate.SharedKeys.v10860, maskMove14), (EN.Certificate.SharedKeys.v11573, maskMove24), (EN.Certificate.SharedKeys.v11728, maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-845889) 16777216, #[(⟨5, 63, 1, 5, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 63, 1, 5, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 695, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01607, maskMove0), (EN.Certificate.SharedKeys.v05321, maskMove29), (EN.Certificate.SharedKeys.v05762, maskMove5), (EN.Certificate.SharedKeys.v06524, maskMove26), (EN.Certificate.SharedKeys.v06924, maskMove6), (EN.Certificate.SharedKeys.v08383, maskMove19), (EN.Certificate.SharedKeys.v08512, maskMove7), (EN.Certificate.SharedKeys.v09254, maskMove20), (EN.Certificate.SharedKeys.v09435, maskMove8), (EN.Certificate.SharedKeys.v09954, maskMove30), (EN.Certificate.SharedKeys.v10166, maskMove13), (EN.Certificate.SharedKeys.v10594, maskMove28), (EN.Certificate.SharedKeys.v10860, maskMove14), (EN.Certificate.SharedKeys.v11166, maskMove23), (EN.Certificate.SharedKeys.v11391, maskMove15), (EN.Certificate.SharedKeys.v11573, maskMove24), (EN.Certificate.SharedKeys.v11728, maskMove16)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-227153) 4194304, #[(⟨5, 63, 1, 5, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 63, 1, 5, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 923, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 927, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01606, maskMove0), (EN.Certificate.SharedKeys.v07177, maskMove31), (EN.Certificate.SharedKeys.v07375, maskMove9), (EN.Certificate.SharedKeys.v07697, maskMove27), (EN.Certificate.SharedKeys.v08010, maskMove10), (EN.Certificate.SharedKeys.v09886, maskMove21), (EN.Certificate.SharedKeys.v10134, maskMove11), (EN.Certificate.SharedKeys.v10512, maskMove22), (EN.Certificate.SharedKeys.v10821, maskMove12), (EN.Certificate.SharedKeys.v09954, maskMove30), (EN.Certificate.SharedKeys.v10166, maskMove13), (EN.Certificate.SharedKeys.v10594, maskMove28), (EN.Certificate.SharedKeys.v10860, maskMove14), (EN.Certificate.SharedKeys.v11166, maskMove23), (EN.Certificate.SharedKeys.v11391, maskMove15), (EN.Certificate.SharedKeys.v11573, maskMove24), (EN.Certificate.SharedKeys.v11728, maskMove16)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-1634371) 67108864, #[(⟨6, 695, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05261, maskMove32), (EN.Certificate.SharedKeys.v16310, maskMove33), (EN.Certificate.SharedKeys.v16977, maskMove34), (EN.Certificate.SharedKeys.v17091, maskMove35), (EN.Certificate.SharedKeys.v18566, maskMove36), (EN.Certificate.SharedKeys.v18162, maskMove37), (EN.Certificate.SharedKeys.v18892, maskMove38), (EN.Certificate.SharedKeys.v21995, maskMove39), (EN.Certificate.SharedKeys.v22619, maskMove40), (EN.Certificate.SharedKeys.v18312, maskMove41), (EN.Certificate.SharedKeys.v22286, maskMove42), (EN.Certificate.SharedKeys.v19238, maskMove43), (EN.Certificate.SharedKeys.v22857, maskMove44), (EN.Certificate.SharedKeys.v25704, maskMove45), (EN.Certificate.SharedKeys.v25930, maskMove46), (EN.Certificate.SharedKeys.v26244, maskMove47), (EN.Certificate.SharedKeys.v26927, maskMove48), (EN.Certificate.SharedKeys.v24181, maskMove49), (EN.Certificate.SharedKeys.v24242, maskMove50), (EN.Certificate.SharedKeys.v24817, maskMove51), (EN.Certificate.SharedKeys.v26465, maskMove52), (EN.Certificate.SharedKeys.v26551, maskMove53), (EN.Certificate.SharedKeys.v26662, maskMove54), (EN.Certificate.SharedKeys.v28210, maskMove55), (EN.Certificate.SharedKeys.v28975, maskMove56), (EN.Certificate.SharedKeys.v27580, maskMove57), (EN.Certificate.SharedKeys.v28395, maskMove58), (EN.Certificate.SharedKeys.v27896, maskMove59), (EN.Certificate.SharedKeys.v29064, maskMove60), (EN.Certificate.SharedKeys.v29181, maskMove61), (EN.Certificate.SharedKeys.v29325, maskMove62), (EN.Certificate.SharedKeys.v29469, maskMove63), (EN.Certificate.SharedKeys.v29638, maskMove64)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-626631) 67108864, #[(⟨6, 695, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05260, maskMove32), (EN.Certificate.SharedKeys.v16443, maskMove65), (EN.Certificate.SharedKeys.v16977, maskMove34), (EN.Certificate.SharedKeys.v18410, maskMove66), (EN.Certificate.SharedKeys.v18566, maskMove36), (EN.Certificate.SharedKeys.v18474, maskMove67), (EN.Certificate.SharedKeys.v18892, maskMove38), (EN.Certificate.SharedKeys.v22551, maskMove68), (EN.Certificate.SharedKeys.v22619, maskMove40), (EN.Certificate.SharedKeys.v22120, maskMove69), (EN.Certificate.SharedKeys.v22286, maskMove42), (EN.Certificate.SharedKeys.v22769, maskMove70), (EN.Certificate.SharedKeys.v22857, maskMove44), (EN.Certificate.SharedKeys.v25874, maskMove71), (EN.Certificate.SharedKeys.v25930, maskMove46), (EN.Certificate.SharedKeys.v26849, maskMove72), (EN.Certificate.SharedKeys.v26927, maskMove48), (EN.Certificate.SharedKeys.v22234, maskMove73), (EN.Certificate.SharedKeys.v24242, maskMove50), (EN.Certificate.SharedKeys.v25791, maskMove74), (EN.Certificate.SharedKeys.v26465, maskMove52), (EN.Certificate.SharedKeys.v26114, maskMove75), (EN.Certificate.SharedKeys.v26662, maskMove54), (EN.Certificate.SharedKeys.v28929, maskMove76), (EN.Certificate.SharedKeys.v28975, maskMove56), (EN.Certificate.SharedKeys.v28329, maskMove77), (EN.Certificate.SharedKeys.v28395, maskMove58), (EN.Certificate.SharedKeys.v29021, maskMove78), (EN.Certificate.SharedKeys.v29064, maskMove60), (EN.Certificate.SharedKeys.v29247, maskMove79), (EN.Certificate.SharedKeys.v29325, maskMove62), (EN.Certificate.SharedKeys.v29547, maskMove80), (EN.Certificate.SharedKeys.v29638, maskMove64)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-2843775) 67108864, #[(⟨6, 695, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2923, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05259, maskMove32), (EN.Certificate.SharedKeys.v16884, maskMove81), (EN.Certificate.SharedKeys.v17091, maskMove35), (EN.Certificate.SharedKeys.v18410, maskMove66), (EN.Certificate.SharedKeys.v18566, maskMove36), (EN.Certificate.SharedKeys.v21864, maskMove82), (EN.Certificate.SharedKeys.v21995, maskMove39), (EN.Certificate.SharedKeys.v22551, maskMove68), (EN.Certificate.SharedKeys.v22619, maskMove40), (EN.Certificate.SharedKeys.v19067, maskMove83), (EN.Certificate.SharedKeys.v19238, maskMove43), (EN.Certificate.SharedKeys.v22769, maskMove70), (EN.Certificate.SharedKeys.v22857, maskMove44), (EN.Certificate.SharedKeys.v26178, maskMove84), (EN.Certificate.SharedKeys.v26244, maskMove47), (EN.Certificate.SharedKeys.v26849, maskMove72), (EN.Certificate.SharedKeys.v26927, maskMove48), (EN.Certificate.SharedKeys.v24659, maskMove85), (EN.Certificate.SharedKeys.v24817, maskMove51), (EN.Certificate.SharedKeys.v25791, maskMove74), (EN.Certificate.SharedKeys.v26465, maskMove52), (EN.Certificate.SharedKeys.v28144, maskMove86), (EN.Certificate.SharedKeys.v28210, maskMove55), (EN.Certificate.SharedKeys.v28929, maskMove76), (EN.Certificate.SharedKeys.v28975, maskMove56), (EN.Certificate.SharedKeys.v27830, maskMove87), (EN.Certificate.SharedKeys.v27896, maskMove59), (EN.Certificate.SharedKeys.v29021, maskMove78), (EN.Certificate.SharedKeys.v29064, maskMove60), (EN.Certificate.SharedKeys.v29391, maskMove88), (EN.Certificate.SharedKeys.v29469, maskMove63), (EN.Certificate.SharedKeys.v29547, maskMove80), (EN.Certificate.SharedKeys.v29638, maskMove64)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-1969093) 67108864, #[(⟨6, 695, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6823, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05258, maskMove32), (EN.Certificate.SharedKeys.v17948, maskMove89), (EN.Certificate.SharedKeys.v18162, maskMove37), (EN.Certificate.SharedKeys.v18474, maskMove67), (EN.Certificate.SharedKeys.v18892, maskMove38), (EN.Certificate.SharedKeys.v21864, maskMove82), (EN.Certificate.SharedKeys.v21995, maskMove39), (EN.Certificate.SharedKeys.v22551, maskMove68), (EN.Certificate.SharedKeys.v22619, maskMove40), (EN.Certificate.SharedKeys.v25676, maskMove90), (EN.Certificate.SharedKeys.v25704, maskMove45), (EN.Certificate.SharedKeys.v25874, maskMove71), (EN.Certificate.SharedKeys.v25930, maskMove46), (EN.Certificate.SharedKeys.v26178, maskMove84), (EN.Certificate.SharedKeys.v26244, maskMove47), (EN.Certificate.SharedKeys.v26849, maskMove72), (EN.Certificate.SharedKeys.v26927, maskMove48), (EN.Certificate.SharedKeys.v25989, maskMove91), (EN.Certificate.SharedKeys.v26551, maskMove53), (EN.Certificate.SharedKeys.v26114, maskMove75), (EN.Certificate.SharedKeys.v26662, maskMove54), (EN.Certificate.SharedKeys.v28144, maskMove86), (EN.Certificate.SharedKeys.v28210, maskMove55), (EN.Certificate.SharedKeys.v28929, maskMove76), (EN.Certificate.SharedKeys.v28975, maskMove56), (EN.Certificate.SharedKeys.v29115, maskMove92), (EN.Certificate.SharedKeys.v29181, maskMove61), (EN.Certificate.SharedKeys.v29247, maskMove79), (EN.Certificate.SharedKeys.v29325, maskMove62), (EN.Certificate.SharedKeys.v29391, maskMove88), (EN.Certificate.SharedKeys.v29469, maskMove63), (EN.Certificate.SharedKeys.v29547, maskMove80), (EN.Certificate.SharedKeys.v29638, maskMove64)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-3076689) 33554432, #[(⟨6, 695, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6830, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05257, maskMove32), (EN.Certificate.SharedKeys.v18133, maskMove93), (EN.Certificate.SharedKeys.v18312, maskMove41), (EN.Certificate.SharedKeys.v22120, maskMove69), (EN.Certificate.SharedKeys.v22286, maskMove42), (EN.Certificate.SharedKeys.v19067, maskMove83), (EN.Certificate.SharedKeys.v19238, maskMove43), (EN.Certificate.SharedKeys.v22769, maskMove70), (EN.Certificate.SharedKeys.v22857, maskMove44), (EN.Certificate.SharedKeys.v25676, maskMove90), (EN.Certificate.SharedKeys.v25704, maskMove45), (EN.Certificate.SharedKeys.v25874, maskMove71), (EN.Certificate.SharedKeys.v25930, maskMove46), (EN.Certificate.SharedKeys.v26178, maskMove84), (EN.Certificate.SharedKeys.v26244, maskMove47), (EN.Certificate.SharedKeys.v26849, maskMove72), (EN.Certificate.SharedKeys.v26927, maskMove48), (EN.Certificate.SharedKeys.v27525, maskMove94), (EN.Certificate.SharedKeys.v27580, maskMove57), (EN.Certificate.SharedKeys.v28329, maskMove77), (EN.Certificate.SharedKeys.v28395, maskMove58), (EN.Certificate.SharedKeys.v27830, maskMove87), (EN.Certificate.SharedKeys.v27896, maskMove59), (EN.Certificate.SharedKeys.v29021, maskMove78), (EN.Certificate.SharedKeys.v29064, maskMove60), (EN.Certificate.SharedKeys.v29115, maskMove92), (EN.Certificate.SharedKeys.v29181, maskMove61), (EN.Certificate.SharedKeys.v29247, maskMove79), (EN.Certificate.SharedKeys.v29325, maskMove62), (EN.Certificate.SharedKeys.v29391, maskMove88), (EN.Certificate.SharedKeys.v29469, maskMove63), (EN.Certificate.SharedKeys.v29547, maskMove80), (EN.Certificate.SharedKeys.v29638, maskMove64)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-220993) 33554432, #[(⟨6, 695, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39526, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05256, maskMove32), (EN.Certificate.SharedKeys.v21829, maskMove95), (EN.Certificate.SharedKeys.v24181, maskMove49), (EN.Certificate.SharedKeys.v22234, maskMove73), (EN.Certificate.SharedKeys.v24242, maskMove50), (EN.Certificate.SharedKeys.v24659, maskMove85), (EN.Certificate.SharedKeys.v24817, maskMove51), (EN.Certificate.SharedKeys.v25791, maskMove74), (EN.Certificate.SharedKeys.v26465, maskMove52), (EN.Certificate.SharedKeys.v25989, maskMove91), (EN.Certificate.SharedKeys.v26551, maskMove53), (EN.Certificate.SharedKeys.v26114, maskMove75), (EN.Certificate.SharedKeys.v26662, maskMove54), (EN.Certificate.SharedKeys.v28144, maskMove86), (EN.Certificate.SharedKeys.v28210, maskMove55), (EN.Certificate.SharedKeys.v28929, maskMove76), (EN.Certificate.SharedKeys.v28975, maskMove56), (EN.Certificate.SharedKeys.v27525, maskMove94), (EN.Certificate.SharedKeys.v27580, maskMove57), (EN.Certificate.SharedKeys.v28329, maskMove77), (EN.Certificate.SharedKeys.v28395, maskMove58), (EN.Certificate.SharedKeys.v27830, maskMove87), (EN.Certificate.SharedKeys.v27896, maskMove59), (EN.Certificate.SharedKeys.v29021, maskMove78), (EN.Certificate.SharedKeys.v29064, maskMove60), (EN.Certificate.SharedKeys.v29115, maskMove92), (EN.Certificate.SharedKeys.v29181, maskMove61), (EN.Certificate.SharedKeys.v29247, maskMove79), (EN.Certificate.SharedKeys.v29325, maskMove62), (EN.Certificate.SharedKeys.v29391, maskMove88), (EN.Certificate.SharedKeys.v29469, maskMove63), (EN.Certificate.SharedKeys.v29547, maskMove80), (EN.Certificate.SharedKeys.v29638, maskMove64)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 1), (0, 1), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-125693) 16777216, #[(⟨4, 31, 0, 0, #[0, 1, 0, 1]⟩, 1), (⟨4, 31, 0, 0, #[0, 2, 0, 1]⟩, -1), (⟨5, 63, 0, 0, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 0, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 127, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 255, 0, 0, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 0, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 0, 0, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 511, 0, 0, #[0, 1, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00535, maskMove96), (EN.Certificate.SharedKeys.v01459, maskMove97), (EN.Certificate.SharedKeys.v01756, maskMove98), (EN.Certificate.SharedKeys.v02801, maskMove99), (EN.Certificate.SharedKeys.v03282, maskMove100), (EN.Certificate.SharedKeys.v02803, maskMove101), (EN.Certificate.SharedKeys.v03283, maskMove102), (EN.Certificate.SharedKeys.v03532, maskMove103), (EN.Certificate.SharedKeys.v03649, maskMove104)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 1), (0, 1), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-227617) 33554432, #[(⟨4, 31, 0, 0, #[0, 1, 0, 1]⟩, 1), (⟨4, 31, 0, 0, #[0, 1, 0, 2]⟩, -1), (⟨5, 187, 4, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 255, 0, 0, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 254, 7, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 0, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 511, 0, 0, #[0, 1, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00532, maskMove96), (EN.Certificate.SharedKeys.v02216, maskMove105), (EN.Certificate.SharedKeys.v02798, maskMove106), (EN.Certificate.SharedKeys.v02803, maskMove101), (EN.Certificate.SharedKeys.v03283, maskMove102), (EN.Certificate.SharedKeys.v03271, maskMove107), (EN.Certificate.SharedKeys.v03528, maskMove108), (EN.Certificate.SharedKeys.v03532, maskMove103), (EN.Certificate.SharedKeys.v03649, maskMove104)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 1), (0, 1), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-869617) 67108864, #[(⟨4, 31, 0, 0, #[0, 1, 0, 1]⟩, 1), (⟨4, 31, 0, 0, #[1, 1, 0, 1]⟩, -1), (⟨5, 63, 0, 0, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 127, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 0, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 255, 0, 0, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 255, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 495, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 511, 0, 0, #[0, 1, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00538, maskMove96), (EN.Certificate.SharedKeys.v01455, maskMove0), (EN.Certificate.SharedKeys.v01756, maskMove98), (EN.Certificate.SharedKeys.v02796, maskMove109), (EN.Certificate.SharedKeys.v03282, maskMove100), (EN.Certificate.SharedKeys.v02798, maskMove106), (EN.Certificate.SharedKeys.v03283, maskMove102), (EN.Certificate.SharedKeys.v03528, maskMove108), (EN.Certificate.SharedKeys.v03649, maskMove104)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 1), (0, 1), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-317097) 33554432, #[(⟨4, 31, 0, 0, #[0, 1, 0, 1]⟩, 1), (⟨4, 31, 0, 0, #[0, 1, 1, 1]⟩, -1), (⟨5, 187, 4, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 223, 0, 0, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 7, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 0, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 255, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 495, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 511, 0, 0, #[0, 1, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00533, maskMove96), (EN.Certificate.SharedKeys.v02210, maskMove110), (EN.Certificate.SharedKeys.v02796, maskMove109), (EN.Certificate.SharedKeys.v02801, maskMove99), (EN.Certificate.SharedKeys.v03282, maskMove100), (EN.Certificate.SharedKeys.v03271, maskMove107), (EN.Certificate.SharedKeys.v03528, maskMove108), (EN.Certificate.SharedKeys.v03532, maskMove103), (EN.Certificate.SharedKeys.v03649, maskMove104)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨187, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-8361) 4194304, #[(⟨5, 187, 4, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 187, 4, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 695, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5879, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02211, maskMove111), (EN.Certificate.SharedKeys.v05268, maskMove112), (EN.Certificate.SharedKeys.v06590, maskMove113), (EN.Certificate.SharedKeys.v07478, maskMove114), (EN.Certificate.SharedKeys.v09032, maskMove115), (EN.Certificate.SharedKeys.v08843, maskMove116), (EN.Certificate.SharedKeys.v09323, maskMove117), (EN.Certificate.SharedKeys.v12087, maskMove118), (EN.Certificate.SharedKeys.v12202, maskMove119), (EN.Certificate.SharedKeys.v09805, maskMove120), (EN.Certificate.SharedKeys.v12592, maskMove121), (EN.Certificate.SharedKeys.v10975, maskMove122), (EN.Certificate.SharedKeys.v13393, maskMove123), (EN.Certificate.SharedKeys.v13603, maskMove124), (EN.Certificate.SharedKeys.v13806, maskMove125), (EN.Certificate.SharedKeys.v14028, maskMove126), (EN.Certificate.SharedKeys.v14304, maskMove127)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05344
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05360

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 3
  source := 187
  destination := 187
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 4
  source := 635
  destination := 635
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 891
  destination := 763
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 4
  source := 2683
  destination := 763
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 4
  source := 2939
  destination := 1783
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 4
  source := 8827
  destination := 766
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 9083
  destination := 1789
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 4
  source := 10875
  destination := 1789
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 4
  source := 11131
  destination := 5879
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 4
  source := 17019
  destination := 5911
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 17275
  destination := 5943
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 19067
  destination := 5943
  witness := ⟨#[2, 1, 0, 5, 4, 3], #[2, 1, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 19323
  destination := 6007
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 4
  source := 25211
  destination := 5949
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 25467
  destination := 6011
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 4
  source := 27259
  destination := 6011
  witness := ⟨#[1, 3, 2, 4, 5, 0], #[5, 0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 27515
  destination := 6015
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 4
  source := 875
  destination := 695
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 2923
  destination := 955
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 9067
  destination := 1781
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 11115
  destination := 5875
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 17259
  destination := 1885
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 19307
  destination := 2013
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 25451
  destination := 6010
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 27499
  destination := 6014
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 8811
  destination := 758
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 10859
  destination := 1781
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 25195
  destination := 5948
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 27243
  destination := 6010
  witness := ⟨#[1, 3, 2, 4, 5, 0], #[5, 0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 17003
  destination := 1780
  witness := ⟨#[3, 1, 2, 4, 0, 5], #[4, 1, 2, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 19051
  destination := 1885
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 3
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 4
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 4
  source := 383
  destination := 255
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 4
  source := 2175
  destination := 703
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 4
  source := 2431
  destination := 767
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 4
  source := 8319
  destination := 703
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 4
  source := 8575
  destination := 767
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 4
  source := 10367
  destination := 1759
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 4
  source := 10623
  destination := 1791
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 4
  source := 16511
  destination := 927
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 4
  source := 16767
  destination := 959
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 4
  source := 18559
  destination := 1887
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 4
  source := 18815
  destination := 1919
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 4
  source := 24703
  destination := 1887
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 4
  source := 24959
  destination := 1919
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 4
  source := 26751
  destination := 2015
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 4
  source := 27007
  destination := 2047
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 4
  source := 8303
  destination := 695
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 4
  source := 8559
  destination := 763
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 4
  source := 10351
  destination := 1751
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 4
  source := 10607
  destination := 1789
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 4
  source := 24687
  destination := 1885
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 4
  source := 24943
  destination := 1917
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 4
  source := 26735
  destination := 2014
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 26991
  destination := 2046
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 4
  source := 367
  destination := 247
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 4
  source := 2415
  destination := 763
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 16751
  destination := 957
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 18799
  destination := 1917
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 2159
  destination := 695
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 18543
  destination := 1885
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 16495
  destination := 923
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 695
  destination := 695
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 2423
  destination := 2423
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 3447
  destination := 2927
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 18807
  destination := 2939
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 19831
  destination := 6895
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 133495
  destination := 6831
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 134519
  destination := 7087
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 149879
  destination := 39535
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 150903
  destination := 39663
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 526711
  destination := 6845
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 527735
  destination := 39543
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 543095
  destination := 7101
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 544119
  destination := 39671
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 657783
  destination := 43823
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 658807
  destination := 43887
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 674167
  destination := 43895
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 675191
  destination := 44015
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1050999
  destination := 41955
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 1052023
  destination := 41959
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 1067383
  destination := 42223
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 1068407
  destination := 44007
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 1182071
  destination := 44009
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1183095
  destination := 44011
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 1198455
  destination := 44463
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1199479
  destination := 44527
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1575287
  destination := 44343
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 1576311
  destination := 44471
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 1591671
  destination := 44407
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 1592695
  destination := 44535
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 1706359
  destination := 44537
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 1707383
  destination := 44539
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 1722743
  destination := 44541
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 1723767
  destination := 44543
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 3415
  destination := 2547
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 19799
  destination := 6891
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 134487
  destination := 6893
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 150871
  destination := 39659
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 527703
  destination := 39539
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 5
  source := 544087
  destination := 39667
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 5
  source := 658775
  destination := 43885
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 5
  source := 675159
  destination := 44014
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 5
  source := 1051991
  destination := 39542
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 5
  source := 1068375
  destination := 43879
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 5
  source := 1183063
  destination := 43893
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 5
  source := 1199447
  destination := 44526
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 5
  source := 1576279
  destination := 44470
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 5
  source := 1592663
  destination := 44534
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 5
  source := 1707351
  destination := 44538
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 5
  source := 1723735
  destination := 44542
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 5
  source := 18775
  destination := 2923
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 5
  source := 149847
  destination := 39527
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 5
  source := 543063
  destination := 7093
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove115 : CheckedMaskMove where
  level := 5
  source := 674135
  destination := 43894
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove116 : CheckedMaskMove where
  level := 5
  source := 1067351
  destination := 42219
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove117 : CheckedMaskMove where
  level := 5
  source := 1198423
  destination := 44462
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove118 : CheckedMaskMove where
  level := 5
  source := 1591639
  destination := 44406
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove119 : CheckedMaskMove where
  level := 5
  source := 1722711
  destination := 44540
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove120 : CheckedMaskMove where
  level := 5
  source := 133463
  destination := 6823
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove121 : CheckedMaskMove where
  level := 5
  source := 657751
  destination := 43821
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove122 : CheckedMaskMove where
  level := 5
  source := 1182039
  destination := 43889
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove123 : CheckedMaskMove where
  level := 5
  source := 1706327
  destination := 44536
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove124 : CheckedMaskMove where
  level := 5
  source := 526679
  destination := 6830
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove125 : CheckedMaskMove where
  level := 5
  source := 1575255
  destination := 44342
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove126 : CheckedMaskMove where
  level := 5
  source := 1050967
  destination := 39526
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove127 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove128 : CheckedMaskMove where
  level := 3
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove129 : CheckedMaskMove where
  level := 3
  source := 319
  destination := 223
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove130 : CheckedMaskMove where
  level := 3
  source := 383
  destination := 255
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove131 : CheckedMaskMove where
  level := 3
  source := 575
  destination := 223
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove132 : CheckedMaskMove where
  level := 3
  source := 639
  destination := 255
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove133 : CheckedMaskMove where
  level := 3
  source := 831
  destination := 495
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove134 : CheckedMaskMove where
  level := 3
  source := 895
  destination := 511
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨187, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-106627) 33554432, #[(⟨5, 187, 4, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 187, 4, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 635, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02216, maskMove0), (EN.Certificate.SharedKeys.v04623, maskMove1), (EN.Certificate.SharedKeys.v06589, maskMove2), (EN.Certificate.SharedKeys.v06590, maskMove3), (EN.Certificate.SharedKeys.v09032, maskMove4), (EN.Certificate.SharedKeys.v06808, maskMove5), (EN.Certificate.SharedKeys.v09321, maskMove6), (EN.Certificate.SharedKeys.v09323, maskMove7), (EN.Certificate.SharedKeys.v12202, maskMove8), (EN.Certificate.SharedKeys.v12426, maskMove9), (EN.Certificate.SharedKeys.v12591, maskMove10), (EN.Certificate.SharedKeys.v12592, maskMove11), (EN.Certificate.SharedKeys.v13393, maskMove12), (EN.Certificate.SharedKeys.v13026, maskMove13), (EN.Certificate.SharedKeys.v13805, maskMove14), (EN.Certificate.SharedKeys.v13806, maskMove15), (EN.Certificate.SharedKeys.v14304, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨187, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-143097) 67108864, #[(⟨5, 187, 4, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 187, 4, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 695, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02212, maskMove0), (EN.Certificate.SharedKeys.v05266, maskMove17), (EN.Certificate.SharedKeys.v06589, maskMove2), (EN.Certificate.SharedKeys.v07478, maskMove18), (EN.Certificate.SharedKeys.v09032, maskMove4), (EN.Certificate.SharedKeys.v08841, maskMove19), (EN.Certificate.SharedKeys.v09321, maskMove6), (EN.Certificate.SharedKeys.v12087, maskMove20), (EN.Certificate.SharedKeys.v12202, maskMove8), (EN.Certificate.SharedKeys.v09804, maskMove21), (EN.Certificate.SharedKeys.v12591, maskMove10), (EN.Certificate.SharedKeys.v10975, maskMove22), (EN.Certificate.SharedKeys.v13393, maskMove12), (EN.Certificate.SharedKeys.v13602, maskMove23), (EN.Certificate.SharedKeys.v13805, maskMove14), (EN.Certificate.SharedKeys.v14028, maskMove24), (EN.Certificate.SharedKeys.v14304, maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨187, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-763469) 67108864, #[(⟨5, 187, 4, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 187, 4, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 758, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5948, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02210, maskMove0), (EN.Certificate.SharedKeys.v05882, maskMove25), (EN.Certificate.SharedKeys.v06808, maskMove5), (EN.Certificate.SharedKeys.v08841, maskMove19), (EN.Certificate.SharedKeys.v09321, maskMove6), (EN.Certificate.SharedKeys.v08843, maskMove26), (EN.Certificate.SharedKeys.v09323, maskMove7), (EN.Certificate.SharedKeys.v12087, maskMove20), (EN.Certificate.SharedKeys.v12202, maskMove8), (EN.Certificate.SharedKeys.v12828, maskMove27), (EN.Certificate.SharedKeys.v13026, maskMove13), (EN.Certificate.SharedKeys.v13602, maskMove23), (EN.Certificate.SharedKeys.v13805, maskMove14), (EN.Certificate.SharedKeys.v13603, maskMove28), (EN.Certificate.SharedKeys.v13806, maskMove15), (EN.Certificate.SharedKeys.v14028, maskMove24), (EN.Certificate.SharedKeys.v14304, maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨187, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-1386209) 67108864, #[(⟨5, 187, 4, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 187, 4, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1780, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02209, maskMove0), (EN.Certificate.SharedKeys.v08600, maskMove29), (EN.Certificate.SharedKeys.v12426, maskMove9), (EN.Certificate.SharedKeys.v09804, maskMove21), (EN.Certificate.SharedKeys.v12591, maskMove10), (EN.Certificate.SharedKeys.v09805, maskMove30), (EN.Certificate.SharedKeys.v12592, maskMove11), (EN.Certificate.SharedKeys.v10975, maskMove22), (EN.Certificate.SharedKeys.v13393, maskMove12), (EN.Certificate.SharedKeys.v12828, maskMove27), (EN.Certificate.SharedKeys.v13026, maskMove13), (EN.Certificate.SharedKeys.v13602, maskMove23), (EN.Certificate.SharedKeys.v13805, maskMove14), (EN.Certificate.SharedKeys.v13603, maskMove28), (EN.Certificate.SharedKeys.v13806, maskMove15), (EN.Certificate.SharedKeys.v14028, maskMove24), (EN.Certificate.SharedKeys.v14304, maskMove16)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-575637) 67108864, #[(⟨5, 63, 0, 0, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 63, 0, 0, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 127, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 255, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1759, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1791, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 927, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01459, maskMove31), (EN.Certificate.SharedKeys.v04129, maskMove32), (EN.Certificate.SharedKeys.v04374, maskMove33), (EN.Certificate.SharedKeys.v05688, maskMove34), (EN.Certificate.SharedKeys.v06813, maskMove35), (EN.Certificate.SharedKeys.v05690, maskMove36), (EN.Certificate.SharedKeys.v06814, maskMove37), (EN.Certificate.SharedKeys.v08480, maskMove38), (EN.Certificate.SharedKeys.v09360, maskMove39), (EN.Certificate.SharedKeys.v07298, maskMove40), (EN.Certificate.SharedKeys.v07868, maskMove41), (EN.Certificate.SharedKeys.v10052, maskMove42), (EN.Certificate.SharedKeys.v10727, maskMove43), (EN.Certificate.SharedKeys.v10054, maskMove44), (EN.Certificate.SharedKeys.v10729, maskMove45), (EN.Certificate.SharedKeys.v11303, maskMove46), (EN.Certificate.SharedKeys.v11638, maskMove47)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (25739) 8388608, #[(⟨5, 63, 0, 0, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 63, 0, 0, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 695, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1791, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01451, maskMove31), (EN.Certificate.SharedKeys.v05267, maskMove48), (EN.Certificate.SharedKeys.v05690, maskMove36), (EN.Certificate.SharedKeys.v06407, maskMove49), (EN.Certificate.SharedKeys.v06814, maskMove37), (EN.Certificate.SharedKeys.v08396, maskMove50), (EN.Certificate.SharedKeys.v08480, maskMove38), (EN.Certificate.SharedKeys.v09180, maskMove51), (EN.Certificate.SharedKeys.v09360, maskMove39), (EN.Certificate.SharedKeys.v09802, maskMove52), (EN.Certificate.SharedKeys.v10054, maskMove44), (EN.Certificate.SharedKeys.v10414, maskMove53), (EN.Certificate.SharedKeys.v10729, maskMove45), (EN.Certificate.SharedKeys.v11078, maskMove54), (EN.Certificate.SharedKeys.v11303, maskMove46), (EN.Certificate.SharedKeys.v11483, maskMove55), (EN.Certificate.SharedKeys.v11638, maskMove47)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-33489) 16777216, #[(⟨5, 63, 0, 0, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 63, 0, 0, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 247, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 255, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1791, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 957, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01455, maskMove31), (EN.Certificate.SharedKeys.v04257, maskMove56), (EN.Certificate.SharedKeys.v04374, maskMove33), (EN.Certificate.SharedKeys.v06405, maskMove57), (EN.Certificate.SharedKeys.v06813, maskMove35), (EN.Certificate.SharedKeys.v06407, maskMove49), (EN.Certificate.SharedKeys.v06814, maskMove37), (EN.Certificate.SharedKeys.v09180, maskMove51), (EN.Certificate.SharedKeys.v09360, maskMove39), (EN.Certificate.SharedKeys.v07628, maskMove58), (EN.Certificate.SharedKeys.v07868, maskMove41), (EN.Certificate.SharedKeys.v10412, maskMove59), (EN.Certificate.SharedKeys.v10727, maskMove43), (EN.Certificate.SharedKeys.v10414, maskMove53), (EN.Certificate.SharedKeys.v10729, maskMove45), (EN.Certificate.SharedKeys.v11483, maskMove55), (EN.Certificate.SharedKeys.v11638, maskMove47)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-614983) 67108864, #[(⟨5, 63, 0, 0, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 63, 0, 0, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 695, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1791, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01452, maskMove31), (EN.Certificate.SharedKeys.v05265, maskMove60), (EN.Certificate.SharedKeys.v05688, maskMove34), (EN.Certificate.SharedKeys.v06405, maskMove57), (EN.Certificate.SharedKeys.v06813, maskMove35), (EN.Certificate.SharedKeys.v08396, maskMove50), (EN.Certificate.SharedKeys.v08480, maskMove38), (EN.Certificate.SharedKeys.v09180, maskMove51), (EN.Certificate.SharedKeys.v09360, maskMove39), (EN.Certificate.SharedKeys.v09800, maskMove61), (EN.Certificate.SharedKeys.v10052, maskMove42), (EN.Certificate.SharedKeys.v10412, maskMove59), (EN.Certificate.SharedKeys.v10727, maskMove43), (EN.Certificate.SharedKeys.v11078, maskMove54), (EN.Certificate.SharedKeys.v11303, maskMove46), (EN.Certificate.SharedKeys.v11483, maskMove55), (EN.Certificate.SharedKeys.v11638, maskMove47)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (47539) 8388608, #[(⟨5, 63, 0, 0, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 63, 0, 0, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 923, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 927, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01450, maskMove31), (EN.Certificate.SharedKeys.v07098, maskMove62), (EN.Certificate.SharedKeys.v07298, maskMove40), (EN.Certificate.SharedKeys.v07628, maskMove58), (EN.Certificate.SharedKeys.v07868, maskMove41), (EN.Certificate.SharedKeys.v09800, maskMove61), (EN.Certificate.SharedKeys.v10052, maskMove42), (EN.Certificate.SharedKeys.v10412, maskMove59), (EN.Certificate.SharedKeys.v10727, maskMove43), (EN.Certificate.SharedKeys.v09802, maskMove52), (EN.Certificate.SharedKeys.v10054, maskMove44), (EN.Certificate.SharedKeys.v10414, maskMove53), (EN.Certificate.SharedKeys.v10729, maskMove45), (EN.Certificate.SharedKeys.v11078, maskMove54), (EN.Certificate.SharedKeys.v11303, maskMove46), (EN.Certificate.SharedKeys.v11483, maskMove55), (EN.Certificate.SharedKeys.v11638, maskMove47)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-259327) 33554432, #[(⟨6, 695, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05268, maskMove63), (EN.Certificate.SharedKeys.v16311, maskMove64), (EN.Certificate.SharedKeys.v16978, maskMove65), (EN.Certificate.SharedKeys.v17080, maskMove66), (EN.Certificate.SharedKeys.v18567, maskMove67), (EN.Certificate.SharedKeys.v18172, maskMove68), (EN.Certificate.SharedKeys.v18899, maskMove69), (EN.Certificate.SharedKeys.v21997, maskMove70), (EN.Certificate.SharedKeys.v22620, maskMove71), (EN.Certificate.SharedKeys.v18298, maskMove72), (EN.Certificate.SharedKeys.v22271, maskMove73), (EN.Certificate.SharedKeys.v19225, maskMove74), (EN.Certificate.SharedKeys.v22843, maskMove75), (EN.Certificate.SharedKeys.v25705, maskMove76), (EN.Certificate.SharedKeys.v25931, maskMove77), (EN.Certificate.SharedKeys.v26227, maskMove78), (EN.Certificate.SharedKeys.v26928, maskMove79), (EN.Certificate.SharedKeys.v24196, maskMove80), (EN.Certificate.SharedKeys.v24256, maskMove81), (EN.Certificate.SharedKeys.v24801, maskMove82), (EN.Certificate.SharedKeys.v26481, maskMove83), (EN.Certificate.SharedKeys.v26582, maskMove84), (EN.Certificate.SharedKeys.v26703, maskMove85), (EN.Certificate.SharedKeys.v28211, maskMove86), (EN.Certificate.SharedKeys.v28976, maskMove87), (EN.Certificate.SharedKeys.v27565, maskMove88), (EN.Certificate.SharedKeys.v28378, maskMove89), (EN.Certificate.SharedKeys.v27879, maskMove90), (EN.Certificate.SharedKeys.v29046, maskMove91), (EN.Certificate.SharedKeys.v29182, maskMove92), (EN.Certificate.SharedKeys.v29326, maskMove93), (EN.Certificate.SharedKeys.v29470, maskMove94), (EN.Certificate.SharedKeys.v29639, maskMove95)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-92125) 33554432, #[(⟨6, 695, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05267, maskMove63), (EN.Certificate.SharedKeys.v16456, maskMove96), (EN.Certificate.SharedKeys.v16978, maskMove65), (EN.Certificate.SharedKeys.v18411, maskMove97), (EN.Certificate.SharedKeys.v18567, maskMove67), (EN.Certificate.SharedKeys.v18502, maskMove98), (EN.Certificate.SharedKeys.v18899, maskMove69), (EN.Certificate.SharedKeys.v22553, maskMove99), (EN.Certificate.SharedKeys.v22620, maskMove71), (EN.Certificate.SharedKeys.v22108, maskMove100), (EN.Certificate.SharedKeys.v22271, maskMove73), (EN.Certificate.SharedKeys.v22754, maskMove101), (EN.Certificate.SharedKeys.v22843, maskMove75), (EN.Certificate.SharedKeys.v25884, maskMove102), (EN.Certificate.SharedKeys.v25931, maskMove77), (EN.Certificate.SharedKeys.v26850, maskMove103), (EN.Certificate.SharedKeys.v26928, maskMove79), (EN.Certificate.SharedKeys.v22265, maskMove104), (EN.Certificate.SharedKeys.v24256, maskMove81), (EN.Certificate.SharedKeys.v25817, maskMove105), (EN.Certificate.SharedKeys.v26481, maskMove83), (EN.Certificate.SharedKeys.v26151, maskMove106), (EN.Certificate.SharedKeys.v26703, maskMove85), (EN.Certificate.SharedKeys.v28930, maskMove107), (EN.Certificate.SharedKeys.v28976, maskMove87), (EN.Certificate.SharedKeys.v28312, maskMove108), (EN.Certificate.SharedKeys.v28378, maskMove89), (EN.Certificate.SharedKeys.v29003, maskMove109), (EN.Certificate.SharedKeys.v29046, maskMove91), (EN.Certificate.SharedKeys.v29248, maskMove110), (EN.Certificate.SharedKeys.v29326, maskMove93), (EN.Certificate.SharedKeys.v29548, maskMove111), (EN.Certificate.SharedKeys.v29639, maskMove95)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (194431) 16777216, #[(⟨6, 695, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2923, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05266, maskMove63), (EN.Certificate.SharedKeys.v16875, maskMove112), (EN.Certificate.SharedKeys.v17080, maskMove66), (EN.Certificate.SharedKeys.v18411, maskMove97), (EN.Certificate.SharedKeys.v18567, maskMove67), (EN.Certificate.SharedKeys.v21867, maskMove113), (EN.Certificate.SharedKeys.v21997, maskMove70), (EN.Certificate.SharedKeys.v22553, maskMove99), (EN.Certificate.SharedKeys.v22620, maskMove71), (EN.Certificate.SharedKeys.v19053, maskMove114), (EN.Certificate.SharedKeys.v19225, maskMove74), (EN.Certificate.SharedKeys.v22754, maskMove101), (EN.Certificate.SharedKeys.v22843, maskMove75), (EN.Certificate.SharedKeys.v26161, maskMove115), (EN.Certificate.SharedKeys.v26227, maskMove78), (EN.Certificate.SharedKeys.v26850, maskMove103), (EN.Certificate.SharedKeys.v26928, maskMove79), (EN.Certificate.SharedKeys.v24648, maskMove116), (EN.Certificate.SharedKeys.v24801, maskMove82), (EN.Certificate.SharedKeys.v25817, maskMove105), (EN.Certificate.SharedKeys.v26481, maskMove83), (EN.Certificate.SharedKeys.v28145, maskMove117), (EN.Certificate.SharedKeys.v28211, maskMove86), (EN.Certificate.SharedKeys.v28930, maskMove107), (EN.Certificate.SharedKeys.v28976, maskMove87), (EN.Certificate.SharedKeys.v27813, maskMove118), (EN.Certificate.SharedKeys.v27879, maskMove90), (EN.Certificate.SharedKeys.v29003, maskMove109), (EN.Certificate.SharedKeys.v29046, maskMove91), (EN.Certificate.SharedKeys.v29392, maskMove119), (EN.Certificate.SharedKeys.v29470, maskMove94), (EN.Certificate.SharedKeys.v29548, maskMove111), (EN.Certificate.SharedKeys.v29639, maskMove95)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-594319) 67108864, #[(⟨6, 695, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6823, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05265, maskMove63), (EN.Certificate.SharedKeys.v17950, maskMove120), (EN.Certificate.SharedKeys.v18172, maskMove68), (EN.Certificate.SharedKeys.v18502, maskMove98), (EN.Certificate.SharedKeys.v18899, maskMove69), (EN.Certificate.SharedKeys.v21867, maskMove113), (EN.Certificate.SharedKeys.v21997, maskMove70), (EN.Certificate.SharedKeys.v22553, maskMove99), (EN.Certificate.SharedKeys.v22620, maskMove71), (EN.Certificate.SharedKeys.v25677, maskMove121), (EN.Certificate.SharedKeys.v25705, maskMove76), (EN.Certificate.SharedKeys.v25884, maskMove102), (EN.Certificate.SharedKeys.v25931, maskMove77), (EN.Certificate.SharedKeys.v26161, maskMove115), (EN.Certificate.SharedKeys.v26227, maskMove78), (EN.Certificate.SharedKeys.v26850, maskMove103), (EN.Certificate.SharedKeys.v26928, maskMove79), (EN.Certificate.SharedKeys.v26017, maskMove122), (EN.Certificate.SharedKeys.v26582, maskMove84), (EN.Certificate.SharedKeys.v26151, maskMove106), (EN.Certificate.SharedKeys.v26703, maskMove85), (EN.Certificate.SharedKeys.v28145, maskMove117), (EN.Certificate.SharedKeys.v28211, maskMove86), (EN.Certificate.SharedKeys.v28930, maskMove107), (EN.Certificate.SharedKeys.v28976, maskMove87), (EN.Certificate.SharedKeys.v29116, maskMove123), (EN.Certificate.SharedKeys.v29182, maskMove92), (EN.Certificate.SharedKeys.v29248, maskMove110), (EN.Certificate.SharedKeys.v29326, maskMove93), (EN.Certificate.SharedKeys.v29392, maskMove119), (EN.Certificate.SharedKeys.v29470, maskMove94), (EN.Certificate.SharedKeys.v29548, maskMove111), (EN.Certificate.SharedKeys.v29639, maskMove95)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-167551) 67108864, #[(⟨6, 695, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6830, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05264, maskMove63), (EN.Certificate.SharedKeys.v18119, maskMove124), (EN.Certificate.SharedKeys.v18298, maskMove72), (EN.Certificate.SharedKeys.v22108, maskMove100), (EN.Certificate.SharedKeys.v22271, maskMove73), (EN.Certificate.SharedKeys.v19053, maskMove114), (EN.Certificate.SharedKeys.v19225, maskMove74), (EN.Certificate.SharedKeys.v22754, maskMove101), (EN.Certificate.SharedKeys.v22843, maskMove75), (EN.Certificate.SharedKeys.v25677, maskMove121), (EN.Certificate.SharedKeys.v25705, maskMove76), (EN.Certificate.SharedKeys.v25884, maskMove102), (EN.Certificate.SharedKeys.v25931, maskMove77), (EN.Certificate.SharedKeys.v26161, maskMove115), (EN.Certificate.SharedKeys.v26227, maskMove78), (EN.Certificate.SharedKeys.v26850, maskMove103), (EN.Certificate.SharedKeys.v26928, maskMove79), (EN.Certificate.SharedKeys.v27510, maskMove125), (EN.Certificate.SharedKeys.v27565, maskMove88), (EN.Certificate.SharedKeys.v28312, maskMove108), (EN.Certificate.SharedKeys.v28378, maskMove89), (EN.Certificate.SharedKeys.v27813, maskMove118), (EN.Certificate.SharedKeys.v27879, maskMove90), (EN.Certificate.SharedKeys.v29003, maskMove109), (EN.Certificate.SharedKeys.v29046, maskMove91), (EN.Certificate.SharedKeys.v29116, maskMove123), (EN.Certificate.SharedKeys.v29182, maskMove92), (EN.Certificate.SharedKeys.v29248, maskMove110), (EN.Certificate.SharedKeys.v29326, maskMove93), (EN.Certificate.SharedKeys.v29392, maskMove119), (EN.Certificate.SharedKeys.v29470, maskMove94), (EN.Certificate.SharedKeys.v29548, maskMove111), (EN.Certificate.SharedKeys.v29639, maskMove95)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-439931) 67108864, #[(⟨6, 695, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39526, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05263, maskMove63), (EN.Certificate.SharedKeys.v21852, maskMove126), (EN.Certificate.SharedKeys.v24196, maskMove80), (EN.Certificate.SharedKeys.v22265, maskMove104), (EN.Certificate.SharedKeys.v24256, maskMove81), (EN.Certificate.SharedKeys.v24648, maskMove116), (EN.Certificate.SharedKeys.v24801, maskMove82), (EN.Certificate.SharedKeys.v25817, maskMove105), (EN.Certificate.SharedKeys.v26481, maskMove83), (EN.Certificate.SharedKeys.v26017, maskMove122), (EN.Certificate.SharedKeys.v26582, maskMove84), (EN.Certificate.SharedKeys.v26151, maskMove106), (EN.Certificate.SharedKeys.v26703, maskMove85), (EN.Certificate.SharedKeys.v28145, maskMove117), (EN.Certificate.SharedKeys.v28211, maskMove86), (EN.Certificate.SharedKeys.v28930, maskMove107), (EN.Certificate.SharedKeys.v28976, maskMove87), (EN.Certificate.SharedKeys.v27510, maskMove125), (EN.Certificate.SharedKeys.v27565, maskMove88), (EN.Certificate.SharedKeys.v28312, maskMove108), (EN.Certificate.SharedKeys.v28378, maskMove89), (EN.Certificate.SharedKeys.v27813, maskMove118), (EN.Certificate.SharedKeys.v27879, maskMove90), (EN.Certificate.SharedKeys.v29003, maskMove109), (EN.Certificate.SharedKeys.v29046, maskMove91), (EN.Certificate.SharedKeys.v29116, maskMove123), (EN.Certificate.SharedKeys.v29182, maskMove92), (EN.Certificate.SharedKeys.v29248, maskMove110), (EN.Certificate.SharedKeys.v29326, maskMove93), (EN.Certificate.SharedKeys.v29392, maskMove119), (EN.Certificate.SharedKeys.v29470, maskMove94), (EN.Certificate.SharedKeys.v29548, maskMove111), (EN.Certificate.SharedKeys.v29639, maskMove95)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 1), (0, 2), #[1, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (97487) 67108864, #[(⟨4, 31, 0, 1, #[1, 0, 0, 1]⟩, 1), (⟨4, 31, 0, 1, #[2, 0, 0, 1]⟩, -1), (⟨5, 63, 0, 1, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 127, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 0, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 0, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 0, 2, #[1, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00571, maskMove127), (EN.Certificate.SharedKeys.v01479, maskMove31), (EN.Certificate.SharedKeys.v01771, maskMove128), (EN.Certificate.SharedKeys.v02816, maskMove129), (EN.Certificate.SharedKeys.v03302, maskMove130), (EN.Certificate.SharedKeys.v02858, maskMove131), (EN.Certificate.SharedKeys.v03320, maskMove132), (EN.Certificate.SharedKeys.v03558, maskMove133), (EN.Certificate.SharedKeys.v03681, maskMove134)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05360
end
