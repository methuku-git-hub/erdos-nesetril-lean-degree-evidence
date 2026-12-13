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
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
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
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P002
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

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows05440

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 3
  source := 311
  destination := 187
  witness := ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 3
  source := 319
  destination := 223
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 3
  source := 375
  destination := 223
  witness := ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 3
  source := 383
  destination := 255
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 3
  source := 823
  destination := 254
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 3
  source := 831
  destination := 495
  witness := ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 3
  source := 887
  destination := 495
  witness := ⟨#[1, 0, 3, 4, 2], #[1, 0, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 3
  source := 895
  destination := 511
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 3
  source := 187
  destination := 187
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 2667
  destination := 695
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 2683
  destination := 763
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 2923
  destination := 955
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 4
  source := 2939
  destination := 1783
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 10859
  destination := 1781
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 4
  source := 10875
  destination := 1789
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 11115
  destination := 5875
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 4
  source := 11131
  destination := 5879
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 19051
  destination := 1885
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 19067
  destination := 5943
  witness := ⟨#[2, 1, 0, 5, 4, 3], #[2, 1, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 19307
  destination := 2013
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 19323
  destination := 6007
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 27243
  destination := 6010
  witness := ⟨#[1, 3, 2, 4, 5, 0], #[5, 0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 27259
  destination := 6011
  witness := ⟨#[1, 3, 2, 4, 5, 0], #[5, 0, 2, 1, 3, 4]⟩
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
  source := 27515
  destination := 6015
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 635
  destination := 635
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 891
  destination := 763
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 8827
  destination := 766
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 9083
  destination := 1789
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 17019
  destination := 5911
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 4
  source := 17275
  destination := 5943
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 4
  source := 25211
  destination := 5949
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 4
  source := 25467
  destination := 6011
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 4
  source := 875
  destination := 695
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 4
  source := 9067
  destination := 1781
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 4
  source := 17259
  destination := 1885
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 4
  source := 25451
  destination := 6010
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 4
  source := 8811
  destination := 758
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 4
  source := 25195
  destination := 5948
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 4
  source := 17003
  destination := 1780
  witness := ⟨#[3, 1, 2, 4, 0, 5], #[4, 1, 2, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 3
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 4
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 4
  source := 383
  destination := 255
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 4
  source := 2175
  destination := 703
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 4
  source := 2431
  destination := 767
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 4
  source := 8319
  destination := 703
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 4
  source := 8575
  destination := 767
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 4
  source := 10367
  destination := 1759
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 4
  source := 10623
  destination := 1791
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 4
  source := 16511
  destination := 927
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 4
  source := 16767
  destination := 959
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 4
  source := 18559
  destination := 1887
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 4
  source := 18815
  destination := 1919
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 4
  source := 24703
  destination := 1887
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 24959
  destination := 1919
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 4
  source := 26751
  destination := 2015
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 4
  source := 27007
  destination := 2047
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 8303
  destination := 695
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 8559
  destination := 763
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 10351
  destination := 1751
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 10607
  destination := 1789
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 24687
  destination := 1885
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 24943
  destination := 1917
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 26735
  destination := 2014
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 26991
  destination := 2046
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 367
  destination := 247
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 2415
  destination := 763
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 16751
  destination := 957
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 18799
  destination := 1917
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 2159
  destination := 695
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 18543
  destination := 1885
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 16495
  destination := 923
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 695
  destination := 695
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 2423
  destination := 2423
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 3447
  destination := 2927
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 18807
  destination := 2939
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 19831
  destination := 6895
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 133495
  destination := 6831
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 134519
  destination := 7087
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 149879
  destination := 39535
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 150903
  destination := 39663
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 526711
  destination := 6845
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 527735
  destination := 39543
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 543095
  destination := 7101
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 544119
  destination := 39671
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 657783
  destination := 43823
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 658807
  destination := 43887
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 674167
  destination := 43895
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 675191
  destination := 44015
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 1050999
  destination := 41955
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 1052023
  destination := 41959
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 1067383
  destination := 42223
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 1068407
  destination := 44007
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 1182071
  destination := 44009
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 1183095
  destination := 44011
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 1198455
  destination := 44463
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 1199479
  destination := 44527
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 1575287
  destination := 44343
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 1576311
  destination := 44471
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 1591671
  destination := 44407
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 5
  source := 1592695
  destination := 44535
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 5
  source := 1706359
  destination := 44537
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 5
  source := 1707383
  destination := 44539
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 5
  source := 1722743
  destination := 44541
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 5
  source := 1723767
  destination := 44543
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 5
  source := 3415
  destination := 2547
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 5
  source := 19799
  destination := 6891
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 5
  source := 134487
  destination := 6893
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 5
  source := 150871
  destination := 39659
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 5
  source := 527703
  destination := 39539
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 5
  source := 544087
  destination := 39667
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 5
  source := 658775
  destination := 43885
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 5
  source := 675159
  destination := 44014
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 5
  source := 1051991
  destination := 39542
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove115 : CheckedMaskMove where
  level := 5
  source := 1068375
  destination := 43879
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove116 : CheckedMaskMove where
  level := 5
  source := 1183063
  destination := 43893
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove117 : CheckedMaskMove where
  level := 5
  source := 1199447
  destination := 44526
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove118 : CheckedMaskMove where
  level := 5
  source := 1576279
  destination := 44470
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove119 : CheckedMaskMove where
  level := 5
  source := 1592663
  destination := 44534
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove120 : CheckedMaskMove where
  level := 5
  source := 1707351
  destination := 44538
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove121 : CheckedMaskMove where
  level := 5
  source := 1723735
  destination := 44542
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove122 : CheckedMaskMove where
  level := 5
  source := 18775
  destination := 2923
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove123 : CheckedMaskMove where
  level := 5
  source := 149847
  destination := 39527
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove124 : CheckedMaskMove where
  level := 5
  source := 543063
  destination := 7093
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove125 : CheckedMaskMove where
  level := 5
  source := 674135
  destination := 43894
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove126 : CheckedMaskMove where
  level := 5
  source := 1067351
  destination := 42219
  witness := ⟨#[1, 2, 0, 6, 5, 3, 4], #[2, 0, 1, 5, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove127 : CheckedMaskMove where
  level := 5
  source := 1198423
  destination := 44462
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove128 : CheckedMaskMove where
  level := 5
  source := 1591639
  destination := 44406
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove129 : CheckedMaskMove where
  level := 5
  source := 1722711
  destination := 44540
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove130 : CheckedMaskMove where
  level := 5
  source := 133463
  destination := 6823
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove131 : CheckedMaskMove where
  level := 5
  source := 657751
  destination := 43821
  witness := ⟨#[0, 3, 4, 1, 2, 6, 5], #[0, 3, 4, 1, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove132 : CheckedMaskMove where
  level := 5
  source := 1182039
  destination := 43889
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove133 : CheckedMaskMove where
  level := 5
  source := 1706327
  destination := 44536
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove134 : CheckedMaskMove where
  level := 5
  source := 526679
  destination := 6830
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove135 : CheckedMaskMove where
  level := 5
  source := 1575255
  destination := 44342
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 1), (0, 2), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-2923403) 67108864, #[(⟨4, 31, 0, 1, #[0, 1, 0, 1]⟩, 1), (⟨4, 31, 0, 1, #[0, 1, 1, 1]⟩, -1), (⟨5, 187, 0, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 223, 0, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 5, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 1, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 255, 0, 1, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 495, 0, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 1, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00554, maskMove0), (EN.Certificate.SharedKeys.v02094, maskMove1), (EN.Certificate.SharedKeys.v02812, maskMove2), (EN.Certificate.SharedKeys.v02877, maskMove3), (EN.Certificate.SharedKeys.v03297, maskMove4), (EN.Certificate.SharedKeys.v03209, maskMove5), (EN.Certificate.SharedKeys.v03555, maskMove6), (EN.Certificate.SharedKeys.v03577, maskMove7), (EN.Certificate.SharedKeys.v03676, maskMove8)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨187, (1, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (270535) 33554432, #[(⟨5, 187, 4, 5, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 187, 4, 5, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 695, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5879, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 9, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 9, 10, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02227, maskMove9), (EN.Certificate.SharedKeys.v05303, maskMove10), (EN.Certificate.SharedKeys.v06611, maskMove11), (EN.Certificate.SharedKeys.v07490, maskMove12), (EN.Certificate.SharedKeys.v09045, maskMove13), (EN.Certificate.SharedKeys.v08857, maskMove14), (EN.Certificate.SharedKeys.v09336, maskMove15), (EN.Certificate.SharedKeys.v12093, maskMove16), (EN.Certificate.SharedKeys.v12214, maskMove17), (EN.Certificate.SharedKeys.v09840, maskMove18), (EN.Certificate.SharedKeys.v12627, maskMove19), (EN.Certificate.SharedKeys.v10987, maskMove20), (EN.Certificate.SharedKeys.v13405, maskMove21), (EN.Certificate.SharedKeys.v13615, maskMove22), (EN.Certificate.SharedKeys.v13818, maskMove23), (EN.Certificate.SharedKeys.v14034, maskMove24), (EN.Certificate.SharedKeys.v14310, maskMove25)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨187, (1, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-361603) 67108864, #[(⟨5, 187, 4, 5, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 187, 4, 5, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 635, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 9, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 9, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 9, 10, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02236, maskMove9), (EN.Certificate.SharedKeys.v04628, maskMove26), (EN.Certificate.SharedKeys.v06596, maskMove27), (EN.Certificate.SharedKeys.v06611, maskMove11), (EN.Certificate.SharedKeys.v09045, maskMove13), (EN.Certificate.SharedKeys.v06789, maskMove28), (EN.Certificate.SharedKeys.v09307, maskMove29), (EN.Certificate.SharedKeys.v09336, maskMove15), (EN.Certificate.SharedKeys.v12214, maskMove17), (EN.Certificate.SharedKeys.v12431, maskMove30), (EN.Certificate.SharedKeys.v12612, maskMove31), (EN.Certificate.SharedKeys.v12627, maskMove19), (EN.Certificate.SharedKeys.v13405, maskMove21), (EN.Certificate.SharedKeys.v13019, maskMove32), (EN.Certificate.SharedKeys.v13811, maskMove33), (EN.Certificate.SharedKeys.v13818, maskMove23), (EN.Certificate.SharedKeys.v14310, maskMove25)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨187, (1, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (1080469) 67108864, #[(⟨5, 187, 4, 5, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 187, 4, 5, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 695, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 9, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 9, 10, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02231, maskMove9), (EN.Certificate.SharedKeys.v05273, maskMove34), (EN.Certificate.SharedKeys.v06596, maskMove27), (EN.Certificate.SharedKeys.v07490, maskMove12), (EN.Certificate.SharedKeys.v09045, maskMove13), (EN.Certificate.SharedKeys.v08813, maskMove35), (EN.Certificate.SharedKeys.v09307, maskMove29), (EN.Certificate.SharedKeys.v12093, maskMove16), (EN.Certificate.SharedKeys.v12214, maskMove17), (EN.Certificate.SharedKeys.v09825, maskMove36), (EN.Certificate.SharedKeys.v12612, maskMove31), (EN.Certificate.SharedKeys.v10987, maskMove20), (EN.Certificate.SharedKeys.v13405, maskMove21), (EN.Certificate.SharedKeys.v13608, maskMove37), (EN.Certificate.SharedKeys.v13811, maskMove33), (EN.Certificate.SharedKeys.v14034, maskMove24), (EN.Certificate.SharedKeys.v14310, maskMove25)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨187, (1, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-3757645) 67108864, #[(⟨5, 187, 4, 5, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 187, 4, 5, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 758, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 9, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 9, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 9, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 9, 10, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02226, maskMove9), (EN.Certificate.SharedKeys.v05860, maskMove38), (EN.Certificate.SharedKeys.v06789, maskMove28), (EN.Certificate.SharedKeys.v08813, maskMove35), (EN.Certificate.SharedKeys.v09307, maskMove29), (EN.Certificate.SharedKeys.v08857, maskMove14), (EN.Certificate.SharedKeys.v09336, maskMove15), (EN.Certificate.SharedKeys.v12093, maskMove16), (EN.Certificate.SharedKeys.v12214, maskMove17), (EN.Certificate.SharedKeys.v12791, maskMove39), (EN.Certificate.SharedKeys.v13019, maskMove32), (EN.Certificate.SharedKeys.v13608, maskMove37), (EN.Certificate.SharedKeys.v13811, maskMove33), (EN.Certificate.SharedKeys.v13615, maskMove22), (EN.Certificate.SharedKeys.v13818, maskMove23), (EN.Certificate.SharedKeys.v14034, maskMove24), (EN.Certificate.SharedKeys.v14310, maskMove25)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨187, (1, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-1818149) 67108864, #[(⟨5, 187, 4, 5, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 187, 4, 5, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1780, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 9, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 9, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 9, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 9, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 9, 10, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02225, maskMove9), (EN.Certificate.SharedKeys.v08613, maskMove40), (EN.Certificate.SharedKeys.v12431, maskMove30), (EN.Certificate.SharedKeys.v09825, maskMove36), (EN.Certificate.SharedKeys.v12612, maskMove31), (EN.Certificate.SharedKeys.v09840, maskMove18), (EN.Certificate.SharedKeys.v12627, maskMove19), (EN.Certificate.SharedKeys.v10987, maskMove20), (EN.Certificate.SharedKeys.v13405, maskMove21), (EN.Certificate.SharedKeys.v12791, maskMove39), (EN.Certificate.SharedKeys.v13019, maskMove32), (EN.Certificate.SharedKeys.v13608, maskMove37), (EN.Certificate.SharedKeys.v13811, maskMove33), (EN.Certificate.SharedKeys.v13615, maskMove22), (EN.Certificate.SharedKeys.v13818, maskMove23), (EN.Certificate.SharedKeys.v14034, maskMove24), (EN.Certificate.SharedKeys.v14310, maskMove25)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1199601) 67108864, #[(⟨5, 63, 0, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 63, 0, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 127, 0, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 0, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 255, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1759, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1791, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 927, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 0, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 0, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01516, maskMove41), (EN.Certificate.SharedKeys.v04146, maskMove42), (EN.Certificate.SharedKeys.v04390, maskMove43), (EN.Certificate.SharedKeys.v05721, maskMove44), (EN.Certificate.SharedKeys.v06838, maskMove45), (EN.Certificate.SharedKeys.v05730, maskMove46), (EN.Certificate.SharedKeys.v06846, maskMove47), (EN.Certificate.SharedKeys.v08502, maskMove48), (EN.Certificate.SharedKeys.v09390, maskMove49), (EN.Certificate.SharedKeys.v07315, maskMove50), (EN.Certificate.SharedKeys.v07899, maskMove51), (EN.Certificate.SharedKeys.v10085, maskMove52), (EN.Certificate.SharedKeys.v10767, maskMove53), (EN.Certificate.SharedKeys.v10094, maskMove54), (EN.Certificate.SharedKeys.v10776, maskMove55), (EN.Certificate.SharedKeys.v11335, maskMove56), (EN.Certificate.SharedKeys.v11675, maskMove57)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-945599) 67108864, #[(⟨5, 63, 0, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 63, 0, 4, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 695, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1791, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 0, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 0, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 0, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 0, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01504, maskMove41), (EN.Certificate.SharedKeys.v05302, maskMove58), (EN.Certificate.SharedKeys.v05730, maskMove46), (EN.Certificate.SharedKeys.v06449, maskMove59), (EN.Certificate.SharedKeys.v06846, maskMove47), (EN.Certificate.SharedKeys.v08408, maskMove60), (EN.Certificate.SharedKeys.v08502, maskMove48), (EN.Certificate.SharedKeys.v09205, maskMove61), (EN.Certificate.SharedKeys.v09390, maskMove49), (EN.Certificate.SharedKeys.v09837, maskMove62), (EN.Certificate.SharedKeys.v10094, maskMove54), (EN.Certificate.SharedKeys.v10456, maskMove63), (EN.Certificate.SharedKeys.v10776, maskMove55), (EN.Certificate.SharedKeys.v11110, maskMove64), (EN.Certificate.SharedKeys.v11335, maskMove56), (EN.Certificate.SharedKeys.v11520, maskMove65), (EN.Certificate.SharedKeys.v11675, maskMove57)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-95293) 33554432, #[(⟨5, 63, 0, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 63, 0, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 247, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 255, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 0, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1791, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 957, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 0, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 0, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01511, maskMove41), (EN.Certificate.SharedKeys.v04262, maskMove66), (EN.Certificate.SharedKeys.v04390, maskMove43), (EN.Certificate.SharedKeys.v06433, maskMove67), (EN.Certificate.SharedKeys.v06838, maskMove45), (EN.Certificate.SharedKeys.v06449, maskMove59), (EN.Certificate.SharedKeys.v06846, maskMove47), (EN.Certificate.SharedKeys.v09205, maskMove61), (EN.Certificate.SharedKeys.v09390, maskMove49), (EN.Certificate.SharedKeys.v07638, maskMove68), (EN.Certificate.SharedKeys.v07899, maskMove51), (EN.Certificate.SharedKeys.v10447, maskMove69), (EN.Certificate.SharedKeys.v10767, maskMove53), (EN.Certificate.SharedKeys.v10456, maskMove63), (EN.Certificate.SharedKeys.v10776, maskMove55), (EN.Certificate.SharedKeys.v11520, maskMove65), (EN.Certificate.SharedKeys.v11675, maskMove57)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-939197) 67108864, #[(⟨5, 63, 0, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 63, 0, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 695, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1791, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01507, maskMove41), (EN.Certificate.SharedKeys.v05286, maskMove70), (EN.Certificate.SharedKeys.v05721, maskMove44), (EN.Certificate.SharedKeys.v06433, maskMove67), (EN.Certificate.SharedKeys.v06838, maskMove45), (EN.Certificate.SharedKeys.v08408, maskMove60), (EN.Certificate.SharedKeys.v08502, maskMove48), (EN.Certificate.SharedKeys.v09205, maskMove61), (EN.Certificate.SharedKeys.v09390, maskMove49), (EN.Certificate.SharedKeys.v09828, maskMove71), (EN.Certificate.SharedKeys.v10085, maskMove52), (EN.Certificate.SharedKeys.v10447, maskMove69), (EN.Certificate.SharedKeys.v10767, maskMove53), (EN.Certificate.SharedKeys.v11110, maskMove64), (EN.Certificate.SharedKeys.v11335, maskMove56), (EN.Certificate.SharedKeys.v11520, maskMove65), (EN.Certificate.SharedKeys.v11675, maskMove57)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (171471) 33554432, #[(⟨5, 63, 0, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 63, 0, 4, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 923, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 927, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 0, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 0, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 0, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 0, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01503, maskMove41), (EN.Certificate.SharedKeys.v07117, maskMove72), (EN.Certificate.SharedKeys.v07315, maskMove50), (EN.Certificate.SharedKeys.v07638, maskMove68), (EN.Certificate.SharedKeys.v07899, maskMove51), (EN.Certificate.SharedKeys.v09828, maskMove71), (EN.Certificate.SharedKeys.v10085, maskMove52), (EN.Certificate.SharedKeys.v10447, maskMove69), (EN.Certificate.SharedKeys.v10767, maskMove53), (EN.Certificate.SharedKeys.v09837, maskMove62), (EN.Certificate.SharedKeys.v10094, maskMove54), (EN.Certificate.SharedKeys.v10456, maskMove63), (EN.Certificate.SharedKeys.v10776, maskMove55), (EN.Certificate.SharedKeys.v11110, maskMove64), (EN.Certificate.SharedKeys.v11335, maskMove56), (EN.Certificate.SharedKeys.v11520, maskMove65), (EN.Certificate.SharedKeys.v11675, maskMove57)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-18227) 67108864, #[(⟨6, 695, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05303, maskMove73), (EN.Certificate.SharedKeys.v16316, maskMove74), (EN.Certificate.SharedKeys.v16985, maskMove75), (EN.Certificate.SharedKeys.v17085, maskMove76), (EN.Certificate.SharedKeys.v18575, maskMove77), (EN.Certificate.SharedKeys.v18177, maskMove78), (EN.Certificate.SharedKeys.v18905, maskMove79), (EN.Certificate.SharedKeys.v22002, maskMove80), (EN.Certificate.SharedKeys.v22628, maskMove81), (EN.Certificate.SharedKeys.v18304, maskMove82), (EN.Certificate.SharedKeys.v22277, maskMove83), (EN.Certificate.SharedKeys.v19230, maskMove84), (EN.Certificate.SharedKeys.v22848, maskMove85), (EN.Certificate.SharedKeys.v25712, maskMove86), (EN.Certificate.SharedKeys.v25939, maskMove87), (EN.Certificate.SharedKeys.v26235, maskMove88), (EN.Certificate.SharedKeys.v26937, maskMove89), (EN.Certificate.SharedKeys.v24199, maskMove90), (EN.Certificate.SharedKeys.v24260, maskMove91), (EN.Certificate.SharedKeys.v24808, maskMove92), (EN.Certificate.SharedKeys.v26486, maskMove93), (EN.Certificate.SharedKeys.v26586, maskMove94), (EN.Certificate.SharedKeys.v26707, maskMove95), (EN.Certificate.SharedKeys.v28219, maskMove96), (EN.Certificate.SharedKeys.v28984, maskMove97), (EN.Certificate.SharedKeys.v27572, maskMove98), (EN.Certificate.SharedKeys.v28386, maskMove99), (EN.Certificate.SharedKeys.v27887, maskMove100), (EN.Certificate.SharedKeys.v29055, maskMove101), (EN.Certificate.SharedKeys.v29187, maskMove102), (EN.Certificate.SharedKeys.v29331, maskMove103), (EN.Certificate.SharedKeys.v29475, maskMove104), (EN.Certificate.SharedKeys.v29644, maskMove105)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-666453) 67108864, #[(⟨6, 695, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05302, maskMove73), (EN.Certificate.SharedKeys.v16459, maskMove106), (EN.Certificate.SharedKeys.v16985, maskMove75), (EN.Certificate.SharedKeys.v18418, maskMove107), (EN.Certificate.SharedKeys.v18575, maskMove77), (EN.Certificate.SharedKeys.v18504, maskMove108), (EN.Certificate.SharedKeys.v18905, maskMove79), (EN.Certificate.SharedKeys.v22560, maskMove109), (EN.Certificate.SharedKeys.v22628, maskMove81), (EN.Certificate.SharedKeys.v22113, maskMove110), (EN.Certificate.SharedKeys.v22277, maskMove83), (EN.Certificate.SharedKeys.v22760, maskMove111), (EN.Certificate.SharedKeys.v22848, maskMove85), (EN.Certificate.SharedKeys.v25891, maskMove112), (EN.Certificate.SharedKeys.v25939, maskMove87), (EN.Certificate.SharedKeys.v26859, maskMove113), (EN.Certificate.SharedKeys.v26937, maskMove89), (EN.Certificate.SharedKeys.v22267, maskMove114), (EN.Certificate.SharedKeys.v24260, maskMove91), (EN.Certificate.SharedKeys.v25821, maskMove115), (EN.Certificate.SharedKeys.v26486, maskMove93), (EN.Certificate.SharedKeys.v26153, maskMove116), (EN.Certificate.SharedKeys.v26707, maskMove95), (EN.Certificate.SharedKeys.v28938, maskMove117), (EN.Certificate.SharedKeys.v28984, maskMove97), (EN.Certificate.SharedKeys.v28320, maskMove118), (EN.Certificate.SharedKeys.v28386, maskMove99), (EN.Certificate.SharedKeys.v29012, maskMove119), (EN.Certificate.SharedKeys.v29055, maskMove101), (EN.Certificate.SharedKeys.v29253, maskMove120), (EN.Certificate.SharedKeys.v29331, maskMove103), (EN.Certificate.SharedKeys.v29553, maskMove121), (EN.Certificate.SharedKeys.v29644, maskMove105)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-268289) 67108864, #[(⟨6, 695, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2923, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05301, maskMove73), (EN.Certificate.SharedKeys.v16877, maskMove122), (EN.Certificate.SharedKeys.v17085, maskMove76), (EN.Certificate.SharedKeys.v18418, maskMove107), (EN.Certificate.SharedKeys.v18575, maskMove77), (EN.Certificate.SharedKeys.v21872, maskMove123), (EN.Certificate.SharedKeys.v22002, maskMove80), (EN.Certificate.SharedKeys.v22560, maskMove109), (EN.Certificate.SharedKeys.v22628, maskMove81), (EN.Certificate.SharedKeys.v19059, maskMove124), (EN.Certificate.SharedKeys.v19230, maskMove84), (EN.Certificate.SharedKeys.v22760, maskMove111), (EN.Certificate.SharedKeys.v22848, maskMove85), (EN.Certificate.SharedKeys.v26169, maskMove125), (EN.Certificate.SharedKeys.v26235, maskMove88), (EN.Certificate.SharedKeys.v26859, maskMove113), (EN.Certificate.SharedKeys.v26937, maskMove89), (EN.Certificate.SharedKeys.v24651, maskMove126), (EN.Certificate.SharedKeys.v24808, maskMove92), (EN.Certificate.SharedKeys.v25821, maskMove115), (EN.Certificate.SharedKeys.v26486, maskMove93), (EN.Certificate.SharedKeys.v28153, maskMove127), (EN.Certificate.SharedKeys.v28219, maskMove96), (EN.Certificate.SharedKeys.v28938, maskMove117), (EN.Certificate.SharedKeys.v28984, maskMove97), (EN.Certificate.SharedKeys.v27821, maskMove128), (EN.Certificate.SharedKeys.v27887, maskMove100), (EN.Certificate.SharedKeys.v29012, maskMove119), (EN.Certificate.SharedKeys.v29055, maskMove101), (EN.Certificate.SharedKeys.v29397, maskMove129), (EN.Certificate.SharedKeys.v29475, maskMove104), (EN.Certificate.SharedKeys.v29553, maskMove121), (EN.Certificate.SharedKeys.v29644, maskMove105)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (179539) 16777216, #[(⟨6, 695, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6823, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05300, maskMove73), (EN.Certificate.SharedKeys.v17952, maskMove130), (EN.Certificate.SharedKeys.v18177, maskMove78), (EN.Certificate.SharedKeys.v18504, maskMove108), (EN.Certificate.SharedKeys.v18905, maskMove79), (EN.Certificate.SharedKeys.v21872, maskMove123), (EN.Certificate.SharedKeys.v22002, maskMove80), (EN.Certificate.SharedKeys.v22560, maskMove109), (EN.Certificate.SharedKeys.v22628, maskMove81), (EN.Certificate.SharedKeys.v25679, maskMove131), (EN.Certificate.SharedKeys.v25712, maskMove86), (EN.Certificate.SharedKeys.v25891, maskMove112), (EN.Certificate.SharedKeys.v25939, maskMove87), (EN.Certificate.SharedKeys.v26169, maskMove125), (EN.Certificate.SharedKeys.v26235, maskMove88), (EN.Certificate.SharedKeys.v26859, maskMove113), (EN.Certificate.SharedKeys.v26937, maskMove89), (EN.Certificate.SharedKeys.v26019, maskMove132), (EN.Certificate.SharedKeys.v26586, maskMove94), (EN.Certificate.SharedKeys.v26153, maskMove116), (EN.Certificate.SharedKeys.v26707, maskMove95), (EN.Certificate.SharedKeys.v28153, maskMove127), (EN.Certificate.SharedKeys.v28219, maskMove96), (EN.Certificate.SharedKeys.v28938, maskMove117), (EN.Certificate.SharedKeys.v28984, maskMove97), (EN.Certificate.SharedKeys.v29121, maskMove133), (EN.Certificate.SharedKeys.v29187, maskMove102), (EN.Certificate.SharedKeys.v29253, maskMove120), (EN.Certificate.SharedKeys.v29331, maskMove103), (EN.Certificate.SharedKeys.v29397, maskMove129), (EN.Certificate.SharedKeys.v29475, maskMove104), (EN.Certificate.SharedKeys.v29553, maskMove121), (EN.Certificate.SharedKeys.v29644, maskMove105)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-1642457) 67108864, #[(⟨6, 695, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6830, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05299, maskMove73), (EN.Certificate.SharedKeys.v18126, maskMove134), (EN.Certificate.SharedKeys.v18304, maskMove82), (EN.Certificate.SharedKeys.v22113, maskMove110), (EN.Certificate.SharedKeys.v22277, maskMove83), (EN.Certificate.SharedKeys.v19059, maskMove124), (EN.Certificate.SharedKeys.v19230, maskMove84), (EN.Certificate.SharedKeys.v22760, maskMove111), (EN.Certificate.SharedKeys.v22848, maskMove85), (EN.Certificate.SharedKeys.v25679, maskMove131), (EN.Certificate.SharedKeys.v25712, maskMove86), (EN.Certificate.SharedKeys.v25891, maskMove112), (EN.Certificate.SharedKeys.v25939, maskMove87), (EN.Certificate.SharedKeys.v26169, maskMove125), (EN.Certificate.SharedKeys.v26235, maskMove88), (EN.Certificate.SharedKeys.v26859, maskMove113), (EN.Certificate.SharedKeys.v26937, maskMove89), (EN.Certificate.SharedKeys.v27517, maskMove135), (EN.Certificate.SharedKeys.v27572, maskMove98), (EN.Certificate.SharedKeys.v28320, maskMove118), (EN.Certificate.SharedKeys.v28386, maskMove99), (EN.Certificate.SharedKeys.v27821, maskMove128), (EN.Certificate.SharedKeys.v27887, maskMove100), (EN.Certificate.SharedKeys.v29012, maskMove119), (EN.Certificate.SharedKeys.v29055, maskMove101), (EN.Certificate.SharedKeys.v29121, maskMove133), (EN.Certificate.SharedKeys.v29187, maskMove102), (EN.Certificate.SharedKeys.v29253, maskMove120), (EN.Certificate.SharedKeys.v29331, maskMove103), (EN.Certificate.SharedKeys.v29397, maskMove129), (EN.Certificate.SharedKeys.v29475, maskMove104), (EN.Certificate.SharedKeys.v29553, maskMove121), (EN.Certificate.SharedKeys.v29644, maskMove105)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05440
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05456

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 4
  source := 695
  destination := 695
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 5
  source := 1050967
  destination := 39526
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 1050999
  destination := 41955
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 1051991
  destination := 39542
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 1052023
  destination := 41959
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 1067351
  destination := 42219
  witness := ⟨#[1, 2, 0, 6, 5, 3, 4], #[2, 0, 1, 5, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 1067383
  destination := 42223
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 1068375
  destination := 43879
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 1068407
  destination := 44007
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 1182039
  destination := 43889
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 1182071
  destination := 44009
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 1183063
  destination := 43893
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 1183095
  destination := 44011
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 1198423
  destination := 44462
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 1198455
  destination := 44463
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 1199447
  destination := 44526
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 1199479
  destination := 44527
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1575255
  destination := 44342
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1575287
  destination := 44343
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1576279
  destination := 44470
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1576311
  destination := 44471
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1591639
  destination := 44406
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1591671
  destination := 44407
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1592663
  destination := 44534
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1592695
  destination := 44535
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1706327
  destination := 44536
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1706359
  destination := 44537
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1707351
  destination := 44538
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1707383
  destination := 44539
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1722711
  destination := 44540
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1722743
  destination := 44541
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1723735
  destination := 44542
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1723767
  destination := 44543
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
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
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
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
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
  source := 567
  destination := 187
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 3
  source := 631
  destination := 223
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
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
  source := 375
  destination := 223
  witness := ⟨#[2, 0, 1, 3, 4], #[1, 2, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 3
  source := 311
  destination := 187
  witness := ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩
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
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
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
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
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
  witness := ⟨#[2, 1, 0, 5, 4, 3], #[2, 1, 0, 5, 4, 3]⟩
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
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 25195
  destination := 5948
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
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
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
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
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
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
  source := 8303
  destination := 695
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 8559
  destination := 763
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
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
  source := 24687
  destination := 1885
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 4
  source := 24943
  destination := 1917
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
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
  source := 2415
  destination := 763
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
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
  source := 18799
  destination := 1917
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 4
  source := 2159
  destination := 695
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 4
  source := 18543
  destination := 1885
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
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
  level := 5
  source := 2423
  destination := 2423
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 5
  source := 3447
  destination := 2927
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 5
  source := 18807
  destination := 2939
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove115 : CheckedMaskMove where
  level := 5
  source := 19831
  destination := 6895
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove116 : CheckedMaskMove where
  level := 5
  source := 133495
  destination := 6831
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove117 : CheckedMaskMove where
  level := 5
  source := 134519
  destination := 7087
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove118 : CheckedMaskMove where
  level := 5
  source := 149879
  destination := 39535
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove119 : CheckedMaskMove where
  level := 5
  source := 150903
  destination := 39663
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove120 : CheckedMaskMove where
  level := 5
  source := 526711
  destination := 6845
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove121 : CheckedMaskMove where
  level := 5
  source := 527735
  destination := 39543
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove122 : CheckedMaskMove where
  level := 5
  source := 543095
  destination := 7101
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove123 : CheckedMaskMove where
  level := 5
  source := 544119
  destination := 39671
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove124 : CheckedMaskMove where
  level := 5
  source := 657783
  destination := 43823
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove125 : CheckedMaskMove where
  level := 5
  source := 658807
  destination := 43887
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove126 : CheckedMaskMove where
  level := 5
  source := 674167
  destination := 43895
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove127 : CheckedMaskMove where
  level := 5
  source := 675191
  destination := 44015
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove128 : CheckedMaskMove where
  level := 5
  source := 1052023
  destination := 41959
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove129 : CheckedMaskMove where
  level := 5
  source := 1068407
  destination := 44007
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-797781) 67108864, #[(⟨6, 695, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39526, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05298, maskMove0), (EN.Certificate.SharedKeys.v21854, maskMove1), (EN.Certificate.SharedKeys.v24199, maskMove2), (EN.Certificate.SharedKeys.v22267, maskMove3), (EN.Certificate.SharedKeys.v24260, maskMove4), (EN.Certificate.SharedKeys.v24651, maskMove5), (EN.Certificate.SharedKeys.v24808, maskMove6), (EN.Certificate.SharedKeys.v25821, maskMove7), (EN.Certificate.SharedKeys.v26486, maskMove8), (EN.Certificate.SharedKeys.v26019, maskMove9), (EN.Certificate.SharedKeys.v26586, maskMove10), (EN.Certificate.SharedKeys.v26153, maskMove11), (EN.Certificate.SharedKeys.v26707, maskMove12), (EN.Certificate.SharedKeys.v28153, maskMove13), (EN.Certificate.SharedKeys.v28219, maskMove14), (EN.Certificate.SharedKeys.v28938, maskMove15), (EN.Certificate.SharedKeys.v28984, maskMove16), (EN.Certificate.SharedKeys.v27517, maskMove17), (EN.Certificate.SharedKeys.v27572, maskMove18), (EN.Certificate.SharedKeys.v28320, maskMove19), (EN.Certificate.SharedKeys.v28386, maskMove20), (EN.Certificate.SharedKeys.v27821, maskMove21), (EN.Certificate.SharedKeys.v27887, maskMove22), (EN.Certificate.SharedKeys.v29012, maskMove23), (EN.Certificate.SharedKeys.v29055, maskMove24), (EN.Certificate.SharedKeys.v29121, maskMove25), (EN.Certificate.SharedKeys.v29187, maskMove26), (EN.Certificate.SharedKeys.v29253, maskMove27), (EN.Certificate.SharedKeys.v29331, maskMove28), (EN.Certificate.SharedKeys.v29397, maskMove29), (EN.Certificate.SharedKeys.v29475, maskMove30), (EN.Certificate.SharedKeys.v29553, maskMove31), (EN.Certificate.SharedKeys.v29644, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 2), #[1, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-599273) 67108864, #[(⟨4, 31, 1, 1, #[1, 0, 0, 1]⟩, 1), (⟨4, 31, 1, 1, #[2, 0, 0, 1]⟩, -1), (⟨5, 63, 1, 1, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 2, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 0, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 0, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 2, 2, #[1, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00606, maskMove33), (EN.Certificate.SharedKeys.v01537, maskMove34), (EN.Certificate.SharedKeys.v01787, maskMove35), (EN.Certificate.SharedKeys.v02802, maskMove36), (EN.Certificate.SharedKeys.v03351, maskMove37), (EN.Certificate.SharedKeys.v02943, maskMove38), (EN.Certificate.SharedKeys.v03477, maskMove39), (EN.Certificate.SharedKeys.v03533, maskMove40), (EN.Certificate.SharedKeys.v03714, maskMove41)]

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
  replayPatternAt 2 ⟨31, (0, 2), (0, 2), #[1, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-939765) 33554432, #[(⟨4, 31, 1, 1, #[1, 0, 0, 1]⟩, 1), (⟨4, 31, 1, 1, #[1, 0, 0, 2]⟩, -1), (⟨5, 187, 5, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 255, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 495, 0, 0, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 511, 2, 2, #[1, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00597, maskMove33), (EN.Certificate.SharedKeys.v02258, maskMove42), (EN.Certificate.SharedKeys.v02943, maskMove38), (EN.Certificate.SharedKeys.v03068, maskMove43), (EN.Certificate.SharedKeys.v03477, maskMove39), (EN.Certificate.SharedKeys.v03102, maskMove44), (EN.Certificate.SharedKeys.v03533, maskMove40), (EN.Certificate.SharedKeys.v03610, maskMove45), (EN.Certificate.SharedKeys.v03714, maskMove41)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 2), #[1, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-1850549) 67108864, #[(⟨4, 31, 1, 1, #[1, 0, 0, 1]⟩, 1), (⟨4, 31, 1, 1, #[1, 1, 0, 1]⟩, -1), (⟨5, 63, 4, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 127, 1, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 6, 6, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 255, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 255, 1, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 511, 2, 2, #[1, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00602, maskMove33), (EN.Certificate.SharedKeys.v01669, maskMove46), (EN.Certificate.SharedKeys.v01787, maskMove35), (EN.Certificate.SharedKeys.v03027, maskMove47), (EN.Certificate.SharedKeys.v03351, maskMove37), (EN.Certificate.SharedKeys.v03068, maskMove43), (EN.Certificate.SharedKeys.v03477, maskMove39), (EN.Certificate.SharedKeys.v03610, maskMove45), (EN.Certificate.SharedKeys.v03714, maskMove41)]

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
  replayPatternAt 2 ⟨31, (0, 2), (0, 2), #[1, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-1769421) 67108864, #[(⟨4, 31, 1, 1, #[1, 0, 0, 1]⟩, 1), (⟨4, 31, 1, 1, #[1, 0, 1, 1]⟩, -1), (⟨5, 187, 0, 0, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 0, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 495, 0, 0, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 255, 1, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 511, 2, 2, #[1, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00599, maskMove33), (EN.Certificate.SharedKeys.v02040, maskMove48), (EN.Certificate.SharedKeys.v02802, maskMove36), (EN.Certificate.SharedKeys.v03027, maskMove47), (EN.Certificate.SharedKeys.v03351, maskMove37), (EN.Certificate.SharedKeys.v03102, maskMove44), (EN.Certificate.SharedKeys.v03533, maskMove40), (EN.Certificate.SharedKeys.v03610, maskMove45), (EN.Certificate.SharedKeys.v03714, maskMove41)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨187, (1, 3), (1, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-1602825) 67108864, #[(⟨5, 187, 5, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 187, 5, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 695, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02253, maskMove49), (EN.Certificate.SharedKeys.v05310, maskMove50), (EN.Certificate.SharedKeys.v06618, maskMove51), (EN.Certificate.SharedKeys.v07534, maskMove52), (EN.Certificate.SharedKeys.v09080, maskMove53), (EN.Certificate.SharedKeys.v08808, maskMove54), (EN.Certificate.SharedKeys.v09302, maskMove55), (EN.Certificate.SharedKeys.v12106, maskMove56), (EN.Certificate.SharedKeys.v12227, maskMove57), (EN.Certificate.SharedKeys.v09952, maskMove58), (EN.Certificate.SharedKeys.v12716, maskMove59), (EN.Certificate.SharedKeys.v11052, maskMove60), (EN.Certificate.SharedKeys.v13448, maskMove61), (EN.Certificate.SharedKeys.v13603, maskMove62), (EN.Certificate.SharedKeys.v13806, maskMove63), (EN.Certificate.SharedKeys.v14042, maskMove64), (EN.Certificate.SharedKeys.v14318, maskMove65)]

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
  replayPatternAt 3 ⟨187, (1, 3), (1, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-118145) 67108864, #[(⟨5, 187, 5, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 187, 5, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 635, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02258, maskMove49), (EN.Certificate.SharedKeys.v04635, maskMove66), (EN.Certificate.SharedKeys.v06618, maskMove51), (EN.Certificate.SharedKeys.v06652, maskMove67), (EN.Certificate.SharedKeys.v09080, maskMove53), (EN.Certificate.SharedKeys.v06770, maskMove68), (EN.Certificate.SharedKeys.v09302, maskMove55), (EN.Certificate.SharedKeys.v09348, maskMove69), (EN.Certificate.SharedKeys.v12227, maskMove57), (EN.Certificate.SharedKeys.v12438, maskMove70), (EN.Certificate.SharedKeys.v12716, maskMove59), (EN.Certificate.SharedKeys.v12740, maskMove71), (EN.Certificate.SharedKeys.v13448, maskMove61), (EN.Certificate.SharedKeys.v13007, maskMove72), (EN.Certificate.SharedKeys.v13806, maskMove63), (EN.Certificate.SharedKeys.v13823, maskMove73), (EN.Certificate.SharedKeys.v14318, maskMove65)]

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
  replayPatternAt 3 ⟨187, (1, 3), (1, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-258653) 33554432, #[(⟨5, 187, 5, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 187, 5, 5, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 695, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02252, maskMove49), (EN.Certificate.SharedKeys.v05406, maskMove74), (EN.Certificate.SharedKeys.v06652, maskMove67), (EN.Certificate.SharedKeys.v07534, maskMove52), (EN.Certificate.SharedKeys.v09080, maskMove53), (EN.Certificate.SharedKeys.v08890, maskMove75), (EN.Certificate.SharedKeys.v09348, maskMove69), (EN.Certificate.SharedKeys.v12106, maskMove56), (EN.Certificate.SharedKeys.v12227, maskMove57), (EN.Certificate.SharedKeys.v10014, maskMove76), (EN.Certificate.SharedKeys.v12740, maskMove71), (EN.Certificate.SharedKeys.v11052, maskMove60), (EN.Certificate.SharedKeys.v13448, maskMove61), (EN.Certificate.SharedKeys.v13620, maskMove77), (EN.Certificate.SharedKeys.v13823, maskMove73), (EN.Certificate.SharedKeys.v14042, maskMove64), (EN.Certificate.SharedKeys.v14318, maskMove65)]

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
  replayPatternAt 3 ⟨187, (1, 3), (1, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (371211) 67108864, #[(⟨5, 187, 5, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 187, 5, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 758, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02251, maskMove49), (EN.Certificate.SharedKeys.v05825, maskMove78), (EN.Certificate.SharedKeys.v06770, maskMove68), (EN.Certificate.SharedKeys.v08808, maskMove54), (EN.Certificate.SharedKeys.v09302, maskMove55), (EN.Certificate.SharedKeys.v08890, maskMove75), (EN.Certificate.SharedKeys.v09348, maskMove69), (EN.Certificate.SharedKeys.v12106, maskMove56), (EN.Certificate.SharedKeys.v12227, maskMove57), (EN.Certificate.SharedKeys.v12749, maskMove79), (EN.Certificate.SharedKeys.v13007, maskMove72), (EN.Certificate.SharedKeys.v13603, maskMove62), (EN.Certificate.SharedKeys.v13806, maskMove63), (EN.Certificate.SharedKeys.v13620, maskMove77), (EN.Certificate.SharedKeys.v13823, maskMove73), (EN.Certificate.SharedKeys.v14042, maskMove64), (EN.Certificate.SharedKeys.v14318, maskMove65)]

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
  replayPatternAt 3 ⟨187, (1, 3), (1, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (511993) 67108864, #[(⟨5, 187, 5, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 187, 5, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 1780, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02250, maskMove49), (EN.Certificate.SharedKeys.v08648, maskMove80), (EN.Certificate.SharedKeys.v12438, maskMove70), (EN.Certificate.SharedKeys.v09952, maskMove58), (EN.Certificate.SharedKeys.v12716, maskMove59), (EN.Certificate.SharedKeys.v10014, maskMove76), (EN.Certificate.SharedKeys.v12740, maskMove71), (EN.Certificate.SharedKeys.v11052, maskMove60), (EN.Certificate.SharedKeys.v13448, maskMove61), (EN.Certificate.SharedKeys.v12749, maskMove79), (EN.Certificate.SharedKeys.v13007, maskMove72), (EN.Certificate.SharedKeys.v13603, maskMove62), (EN.Certificate.SharedKeys.v13806, maskMove63), (EN.Certificate.SharedKeys.v13620, maskMove77), (EN.Certificate.SharedKeys.v13823, maskMove73), (EN.Certificate.SharedKeys.v14042, maskMove64), (EN.Certificate.SharedKeys.v14318, maskMove65)]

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
  replayPatternAt 3 ⟨63, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-204165) 67108864, #[(⟨5, 63, 1, 1, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 63, 1, 1, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 127, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1759, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1791, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 927, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01537, maskMove34), (EN.Certificate.SharedKeys.v04152, maskMove81), (EN.Certificate.SharedKeys.v04396, maskMove82), (EN.Certificate.SharedKeys.v05689, maskMove83), (EN.Certificate.SharedKeys.v06857, maskMove84), (EN.Certificate.SharedKeys.v05745, maskMove85), (EN.Certificate.SharedKeys.v06913, maskMove86), (EN.Certificate.SharedKeys.v08481, maskMove87), (EN.Certificate.SharedKeys.v09404, maskMove88), (EN.Certificate.SharedKeys.v07357, maskMove89), (EN.Certificate.SharedKeys.v07982, maskMove90), (EN.Certificate.SharedKeys.v10113, maskMove91), (EN.Certificate.SharedKeys.v10795, maskMove92), (EN.Certificate.SharedKeys.v10141, maskMove93), (EN.Certificate.SharedKeys.v10828, maskMove94), (EN.Certificate.SharedKeys.v11342, maskMove95), (EN.Certificate.SharedKeys.v11682, maskMove96)]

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
  replayPatternAt 3 ⟨63, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-133059) 33554432, #[(⟨5, 63, 1, 1, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 63, 1, 1, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 695, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1791, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01525, maskMove34), (EN.Certificate.SharedKeys.v05309, maskMove97), (EN.Certificate.SharedKeys.v05745, maskMove85), (EN.Certificate.SharedKeys.v06512, maskMove98), (EN.Certificate.SharedKeys.v06913, maskMove86), (EN.Certificate.SharedKeys.v08341, maskMove99), (EN.Certificate.SharedKeys.v08481, maskMove87), (EN.Certificate.SharedKeys.v09219, maskMove100), (EN.Certificate.SharedKeys.v09404, maskMove88), (EN.Certificate.SharedKeys.v09949, maskMove101), (EN.Certificate.SharedKeys.v10141, maskMove93), (EN.Certificate.SharedKeys.v10582, maskMove102), (EN.Certificate.SharedKeys.v10828, maskMove94), (EN.Certificate.SharedKeys.v11117, maskMove103), (EN.Certificate.SharedKeys.v11342, maskMove95), (EN.Certificate.SharedKeys.v11527, maskMove104), (EN.Certificate.SharedKeys.v11682, maskMove96)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-5627) 33554432, #[(⟨5, 63, 1, 1, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 63, 1, 1, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 247, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 255, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1791, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 957, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01532, maskMove34), (EN.Certificate.SharedKeys.v04275, maskMove105), (EN.Certificate.SharedKeys.v04396, maskMove82), (EN.Certificate.SharedKeys.v06461, maskMove106), (EN.Certificate.SharedKeys.v06857, maskMove84), (EN.Certificate.SharedKeys.v06512, maskMove98), (EN.Certificate.SharedKeys.v06913, maskMove86), (EN.Certificate.SharedKeys.v09219, maskMove100), (EN.Certificate.SharedKeys.v09404, maskMove88), (EN.Certificate.SharedKeys.v07679, maskMove107), (EN.Certificate.SharedKeys.v07982, maskMove90), (EN.Certificate.SharedKeys.v10475, maskMove108), (EN.Certificate.SharedKeys.v10795, maskMove92), (EN.Certificate.SharedKeys.v10582, maskMove102), (EN.Certificate.SharedKeys.v10828, maskMove94), (EN.Certificate.SharedKeys.v11527, maskMove104), (EN.Certificate.SharedKeys.v11682, maskMove96)]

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
  replayPatternAt 3 ⟨63, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-162757) 16777216, #[(⟨5, 63, 1, 1, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 63, 1, 1, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 695, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1791, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01528, maskMove34), (EN.Certificate.SharedKeys.v05216, maskMove109), (EN.Certificate.SharedKeys.v05689, maskMove83), (EN.Certificate.SharedKeys.v06461, maskMove106), (EN.Certificate.SharedKeys.v06857, maskMove84), (EN.Certificate.SharedKeys.v08341, maskMove99), (EN.Certificate.SharedKeys.v08481, maskMove87), (EN.Certificate.SharedKeys.v09219, maskMove100), (EN.Certificate.SharedKeys.v09404, maskMove88), (EN.Certificate.SharedKeys.v09856, maskMove110), (EN.Certificate.SharedKeys.v10113, maskMove91), (EN.Certificate.SharedKeys.v10475, maskMove108), (EN.Certificate.SharedKeys.v10795, maskMove92), (EN.Certificate.SharedKeys.v11117, maskMove103), (EN.Certificate.SharedKeys.v11342, maskMove95), (EN.Certificate.SharedKeys.v11527, maskMove104), (EN.Certificate.SharedKeys.v11682, maskMove96)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-330877) 16777216, #[(⟨5, 63, 1, 1, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 63, 1, 1, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 923, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 927, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01524, maskMove34), (EN.Certificate.SharedKeys.v07156, maskMove111), (EN.Certificate.SharedKeys.v07357, maskMove89), (EN.Certificate.SharedKeys.v07679, maskMove107), (EN.Certificate.SharedKeys.v07982, maskMove90), (EN.Certificate.SharedKeys.v09856, maskMove110), (EN.Certificate.SharedKeys.v10113, maskMove91), (EN.Certificate.SharedKeys.v10475, maskMove108), (EN.Certificate.SharedKeys.v10795, maskMove92), (EN.Certificate.SharedKeys.v09949, maskMove101), (EN.Certificate.SharedKeys.v10141, maskMove93), (EN.Certificate.SharedKeys.v10582, maskMove102), (EN.Certificate.SharedKeys.v10828, maskMove94), (EN.Certificate.SharedKeys.v11117, maskMove103), (EN.Certificate.SharedKeys.v11342, maskMove95), (EN.Certificate.SharedKeys.v11527, maskMove104), (EN.Certificate.SharedKeys.v11682, maskMove96)]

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
  replayPatternAt 4 ⟨695, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (1381193) 67108864, #[(⟨6, 695, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05310, maskMove0), (EN.Certificate.SharedKeys.v16317, maskMove112), (EN.Certificate.SharedKeys.v16986, maskMove113), (EN.Certificate.SharedKeys.v17093, maskMove114), (EN.Certificate.SharedKeys.v18584, maskMove115), (EN.Certificate.SharedKeys.v18164, maskMove116), (EN.Certificate.SharedKeys.v18893, maskMove117), (EN.Certificate.SharedKeys.v22004, maskMove118), (EN.Certificate.SharedKeys.v22630, maskMove119), (EN.Certificate.SharedKeys.v18322, maskMove120), (EN.Certificate.SharedKeys.v22298, maskMove121), (EN.Certificate.SharedKeys.v19241, maskMove122), (EN.Certificate.SharedKeys.v22861, maskMove123), (EN.Certificate.SharedKeys.v25705, maskMove124), (EN.Certificate.SharedKeys.v25931, maskMove125), (EN.Certificate.SharedKeys.v26246, maskMove126), (EN.Certificate.SharedKeys.v26938, maskMove127), (EN.Certificate.SharedKeys.v24206, maskMove2), (EN.Certificate.SharedKeys.v24262, maskMove128), (EN.Certificate.SharedKeys.v24835, maskMove6), (EN.Certificate.SharedKeys.v26488, maskMove129), (EN.Certificate.SharedKeys.v26576, maskMove10), (EN.Certificate.SharedKeys.v26697, maskMove12), (EN.Certificate.SharedKeys.v28220, maskMove14), (EN.Certificate.SharedKeys.v28985, maskMove16), (EN.Certificate.SharedKeys.v27582, maskMove18), (EN.Certificate.SharedKeys.v28397, maskMove20), (EN.Certificate.SharedKeys.v27898, maskMove22), (EN.Certificate.SharedKeys.v29066, maskMove24), (EN.Certificate.SharedKeys.v29188, maskMove26), (EN.Certificate.SharedKeys.v29332, maskMove28), (EN.Certificate.SharedKeys.v29476, maskMove30), (EN.Certificate.SharedKeys.v29645, maskMove32)]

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

end EN.Certificate.ReplayDegreeRows.Rows05456
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05472

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 4
  source := 695
  destination := 695
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 5
  source := 3415
  destination := 2547
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 3447
  destination := 2927
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 19799
  destination := 6891
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 19831
  destination := 6895
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 134487
  destination := 6893
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 134519
  destination := 7087
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 150871
  destination := 39659
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 150903
  destination := 39663
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 527703
  destination := 39539
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 527735
  destination := 39543
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 544087
  destination := 39667
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 544119
  destination := 39671
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 658775
  destination := 43885
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 658807
  destination := 43887
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 675159
  destination := 44014
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 675191
  destination := 44015
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1051991
  destination := 39542
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1052023
  destination := 41959
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1068375
  destination := 43879
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1068407
  destination := 44007
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1183063
  destination := 43893
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1183095
  destination := 44011
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1199447
  destination := 44526
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1199479
  destination := 44527
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1576279
  destination := 44470
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1576311
  destination := 44471
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1592663
  destination := 44534
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1592695
  destination := 44535
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1707351
  destination := 44538
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1707383
  destination := 44539
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1723735
  destination := 44542
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1723767
  destination := 44543
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 18775
  destination := 2923
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 18807
  destination := 2939
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 149847
  destination := 39527
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 149879
  destination := 39535
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 543063
  destination := 7093
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 543095
  destination := 7101
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 674135
  destination := 43894
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 674167
  destination := 43895
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1067351
  destination := 42219
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1067383
  destination := 42223
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1198423
  destination := 44462
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1198455
  destination := 44463
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1591639
  destination := 44406
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1591671
  destination := 44407
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1722711
  destination := 44540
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
  source := 133463
  destination := 6823
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 133495
  destination := 6831
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 657751
  destination := 43821
  witness := ⟨#[0, 3, 4, 1, 2, 6, 5], #[0, 3, 4, 1, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 657783
  destination := 43823
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1182039
  destination := 43889
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1182071
  destination := 44009
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1706327
  destination := 44536
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1706359
  destination := 44537
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 526679
  destination := 6830
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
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
  source := 1575255
  destination := 44342
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1575287
  destination := 44343
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1050967
  destination := 39526
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1050999
  destination := 41955
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 3
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 383
  destination := 255
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 2175
  destination := 703
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 2431
  destination := 767
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 8319
  destination := 703
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 8575
  destination := 767
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 10367
  destination := 1759
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 10623
  destination := 1791
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 16511
  destination := 927
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 16767
  destination := 959
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 18559
  destination := 1887
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 18815
  destination := 1919
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 24703
  destination := 1887
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 24959
  destination := 1919
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 26751
  destination := 2015
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 27007
  destination := 2047
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 8303
  destination := 695
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 8559
  destination := 763
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 10351
  destination := 1751
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 10607
  destination := 1789
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 24687
  destination := 1885
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 24943
  destination := 1917
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 26735
  destination := 2014
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 26991
  destination := 2046
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 367
  destination := 247
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 2415
  destination := 763
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 16751
  destination := 957
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 18799
  destination := 1917
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 2159
  destination := 695
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 18543
  destination := 1885
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 16495
  destination := 923
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 2423
  destination := 2423
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 1052023
  destination := 41959
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 1068407
  destination := 44007
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-159063) 67108864, #[(⟨6, 695, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05309, maskMove0), (EN.Certificate.SharedKeys.v16460, maskMove1), (EN.Certificate.SharedKeys.v16986, maskMove2), (EN.Certificate.SharedKeys.v18419, maskMove3), (EN.Certificate.SharedKeys.v18584, maskMove4), (EN.Certificate.SharedKeys.v18497, maskMove5), (EN.Certificate.SharedKeys.v18893, maskMove6), (EN.Certificate.SharedKeys.v22562, maskMove7), (EN.Certificate.SharedKeys.v22630, maskMove8), (EN.Certificate.SharedKeys.v22123, maskMove9), (EN.Certificate.SharedKeys.v22298, maskMove10), (EN.Certificate.SharedKeys.v22773, maskMove11), (EN.Certificate.SharedKeys.v22861, maskMove12), (EN.Certificate.SharedKeys.v25875, maskMove13), (EN.Certificate.SharedKeys.v25931, maskMove14), (EN.Certificate.SharedKeys.v26860, maskMove15), (EN.Certificate.SharedKeys.v26938, maskMove16), (EN.Certificate.SharedKeys.v22268, maskMove17), (EN.Certificate.SharedKeys.v24262, maskMove18), (EN.Certificate.SharedKeys.v25828, maskMove19), (EN.Certificate.SharedKeys.v26488, maskMove20), (EN.Certificate.SharedKeys.v26140, maskMove21), (EN.Certificate.SharedKeys.v26697, maskMove22), (EN.Certificate.SharedKeys.v28939, maskMove23), (EN.Certificate.SharedKeys.v28985, maskMove24), (EN.Certificate.SharedKeys.v28331, maskMove25), (EN.Certificate.SharedKeys.v28397, maskMove26), (EN.Certificate.SharedKeys.v29023, maskMove27), (EN.Certificate.SharedKeys.v29066, maskMove28), (EN.Certificate.SharedKeys.v29254, maskMove29), (EN.Certificate.SharedKeys.v29332, maskMove30), (EN.Certificate.SharedKeys.v29554, maskMove31), (EN.Certificate.SharedKeys.v29645, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-145535) 33554432, #[(⟨6, 695, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2923, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05308, maskMove0), (EN.Certificate.SharedKeys.v16887, maskMove33), (EN.Certificate.SharedKeys.v17093, maskMove34), (EN.Certificate.SharedKeys.v18419, maskMove3), (EN.Certificate.SharedKeys.v18584, maskMove4), (EN.Certificate.SharedKeys.v21875, maskMove35), (EN.Certificate.SharedKeys.v22004, maskMove36), (EN.Certificate.SharedKeys.v22562, maskMove7), (EN.Certificate.SharedKeys.v22630, maskMove8), (EN.Certificate.SharedKeys.v19070, maskMove37), (EN.Certificate.SharedKeys.v19241, maskMove38), (EN.Certificate.SharedKeys.v22773, maskMove11), (EN.Certificate.SharedKeys.v22861, maskMove12), (EN.Certificate.SharedKeys.v26180, maskMove39), (EN.Certificate.SharedKeys.v26246, maskMove40), (EN.Certificate.SharedKeys.v26860, maskMove15), (EN.Certificate.SharedKeys.v26938, maskMove16), (EN.Certificate.SharedKeys.v24668, maskMove41), (EN.Certificate.SharedKeys.v24835, maskMove42), (EN.Certificate.SharedKeys.v25828, maskMove19), (EN.Certificate.SharedKeys.v26488, maskMove20), (EN.Certificate.SharedKeys.v28154, maskMove43), (EN.Certificate.SharedKeys.v28220, maskMove44), (EN.Certificate.SharedKeys.v28939, maskMove23), (EN.Certificate.SharedKeys.v28985, maskMove24), (EN.Certificate.SharedKeys.v27832, maskMove45), (EN.Certificate.SharedKeys.v27898, maskMove46), (EN.Certificate.SharedKeys.v29023, maskMove27), (EN.Certificate.SharedKeys.v29066, maskMove28), (EN.Certificate.SharedKeys.v29398, maskMove47), (EN.Certificate.SharedKeys.v29476, maskMove48), (EN.Certificate.SharedKeys.v29554, maskMove31), (EN.Certificate.SharedKeys.v29645, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-74009) 67108864, #[(⟨6, 695, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6823, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05307, maskMove0), (EN.Certificate.SharedKeys.v17942, maskMove49), (EN.Certificate.SharedKeys.v18164, maskMove50), (EN.Certificate.SharedKeys.v18497, maskMove5), (EN.Certificate.SharedKeys.v18893, maskMove6), (EN.Certificate.SharedKeys.v21875, maskMove35), (EN.Certificate.SharedKeys.v22004, maskMove36), (EN.Certificate.SharedKeys.v22562, maskMove7), (EN.Certificate.SharedKeys.v22630, maskMove8), (EN.Certificate.SharedKeys.v25668, maskMove51), (EN.Certificate.SharedKeys.v25705, maskMove52), (EN.Certificate.SharedKeys.v25875, maskMove13), (EN.Certificate.SharedKeys.v25931, maskMove14), (EN.Certificate.SharedKeys.v26180, maskMove39), (EN.Certificate.SharedKeys.v26246, maskMove40), (EN.Certificate.SharedKeys.v26860, maskMove15), (EN.Certificate.SharedKeys.v26938, maskMove16), (EN.Certificate.SharedKeys.v26006, maskMove53), (EN.Certificate.SharedKeys.v26576, maskMove54), (EN.Certificate.SharedKeys.v26140, maskMove21), (EN.Certificate.SharedKeys.v26697, maskMove22), (EN.Certificate.SharedKeys.v28154, maskMove43), (EN.Certificate.SharedKeys.v28220, maskMove44), (EN.Certificate.SharedKeys.v28939, maskMove23), (EN.Certificate.SharedKeys.v28985, maskMove24), (EN.Certificate.SharedKeys.v29122, maskMove55), (EN.Certificate.SharedKeys.v29188, maskMove56), (EN.Certificate.SharedKeys.v29254, maskMove29), (EN.Certificate.SharedKeys.v29332, maskMove30), (EN.Certificate.SharedKeys.v29398, maskMove47), (EN.Certificate.SharedKeys.v29476, maskMove48), (EN.Certificate.SharedKeys.v29554, maskMove31), (EN.Certificate.SharedKeys.v29645, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (320335) 67108864, #[(⟨6, 695, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6830, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05306, maskMove0), (EN.Certificate.SharedKeys.v18134, maskMove57), (EN.Certificate.SharedKeys.v18322, maskMove58), (EN.Certificate.SharedKeys.v22123, maskMove9), (EN.Certificate.SharedKeys.v22298, maskMove10), (EN.Certificate.SharedKeys.v19070, maskMove37), (EN.Certificate.SharedKeys.v19241, maskMove38), (EN.Certificate.SharedKeys.v22773, maskMove11), (EN.Certificate.SharedKeys.v22861, maskMove12), (EN.Certificate.SharedKeys.v25668, maskMove51), (EN.Certificate.SharedKeys.v25705, maskMove52), (EN.Certificate.SharedKeys.v25875, maskMove13), (EN.Certificate.SharedKeys.v25931, maskMove14), (EN.Certificate.SharedKeys.v26180, maskMove39), (EN.Certificate.SharedKeys.v26246, maskMove40), (EN.Certificate.SharedKeys.v26860, maskMove15), (EN.Certificate.SharedKeys.v26938, maskMove16), (EN.Certificate.SharedKeys.v27527, maskMove59), (EN.Certificate.SharedKeys.v27582, maskMove60), (EN.Certificate.SharedKeys.v28331, maskMove25), (EN.Certificate.SharedKeys.v28397, maskMove26), (EN.Certificate.SharedKeys.v27832, maskMove45), (EN.Certificate.SharedKeys.v27898, maskMove46), (EN.Certificate.SharedKeys.v29023, maskMove27), (EN.Certificate.SharedKeys.v29066, maskMove28), (EN.Certificate.SharedKeys.v29122, maskMove55), (EN.Certificate.SharedKeys.v29188, maskMove56), (EN.Certificate.SharedKeys.v29254, maskMove29), (EN.Certificate.SharedKeys.v29332, maskMove30), (EN.Certificate.SharedKeys.v29398, maskMove47), (EN.Certificate.SharedKeys.v29476, maskMove48), (EN.Certificate.SharedKeys.v29554, maskMove31), (EN.Certificate.SharedKeys.v29645, maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-36205) 67108864, #[(⟨6, 695, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39526, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05305, maskMove0), (EN.Certificate.SharedKeys.v21855, maskMove61), (EN.Certificate.SharedKeys.v24206, maskMove62), (EN.Certificate.SharedKeys.v22268, maskMove17), (EN.Certificate.SharedKeys.v24262, maskMove18), (EN.Certificate.SharedKeys.v24668, maskMove41), (EN.Certificate.SharedKeys.v24835, maskMove42), (EN.Certificate.SharedKeys.v25828, maskMove19), (EN.Certificate.SharedKeys.v26488, maskMove20), (EN.Certificate.SharedKeys.v26006, maskMove53), (EN.Certificate.SharedKeys.v26576, maskMove54), (EN.Certificate.SharedKeys.v26140, maskMove21), (EN.Certificate.SharedKeys.v26697, maskMove22), (EN.Certificate.SharedKeys.v28154, maskMove43), (EN.Certificate.SharedKeys.v28220, maskMove44), (EN.Certificate.SharedKeys.v28939, maskMove23), (EN.Certificate.SharedKeys.v28985, maskMove24), (EN.Certificate.SharedKeys.v27527, maskMove59), (EN.Certificate.SharedKeys.v27582, maskMove60), (EN.Certificate.SharedKeys.v28331, maskMove25), (EN.Certificate.SharedKeys.v28397, maskMove26), (EN.Certificate.SharedKeys.v27832, maskMove45), (EN.Certificate.SharedKeys.v27898, maskMove46), (EN.Certificate.SharedKeys.v29023, maskMove27), (EN.Certificate.SharedKeys.v29066, maskMove28), (EN.Certificate.SharedKeys.v29122, maskMove55), (EN.Certificate.SharedKeys.v29188, maskMove56), (EN.Certificate.SharedKeys.v29254, maskMove29), (EN.Certificate.SharedKeys.v29332, maskMove30), (EN.Certificate.SharedKeys.v29398, maskMove47), (EN.Certificate.SharedKeys.v29476, maskMove48), (EN.Certificate.SharedKeys.v29554, maskMove31), (EN.Certificate.SharedKeys.v29645, maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-1668977) 33554432, #[(⟨5, 63, 1, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 63, 1, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 127, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1759, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1791, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 927, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01574, maskMove63), (EN.Certificate.SharedKeys.v04164, maskMove64), (EN.Certificate.SharedKeys.v04408, maskMove65), (EN.Certificate.SharedKeys.v05715, maskMove66), (EN.Certificate.SharedKeys.v06877, maskMove67), (EN.Certificate.SharedKeys.v05757, maskMove68), (EN.Certificate.SharedKeys.v06919, maskMove69), (EN.Certificate.SharedKeys.v08497, maskMove70), (EN.Certificate.SharedKeys.v09415, maskMove71), (EN.Certificate.SharedKeys.v07337, maskMove72), (EN.Certificate.SharedKeys.v07956, maskMove73), (EN.Certificate.SharedKeys.v10118, maskMove74), (EN.Certificate.SharedKeys.v10800, maskMove75), (EN.Certificate.SharedKeys.v10147, maskMove76), (EN.Certificate.SharedKeys.v10834, maskMove77), (EN.Certificate.SharedKeys.v11355, maskMove78), (EN.Certificate.SharedKeys.v11695, maskMove79)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1243859) 67108864, #[(⟨5, 63, 1, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 63, 1, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 695, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1791, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01562, maskMove63), (EN.Certificate.SharedKeys.v05316, maskMove80), (EN.Certificate.SharedKeys.v05757, maskMove68), (EN.Certificate.SharedKeys.v06519, maskMove81), (EN.Certificate.SharedKeys.v06919, maskMove69), (EN.Certificate.SharedKeys.v08361, maskMove82), (EN.Certificate.SharedKeys.v08497, maskMove70), (EN.Certificate.SharedKeys.v09232, maskMove83), (EN.Certificate.SharedKeys.v09415, maskMove71), (EN.Certificate.SharedKeys.v09914, maskMove84), (EN.Certificate.SharedKeys.v10147, maskMove76), (EN.Certificate.SharedKeys.v10540, maskMove85), (EN.Certificate.SharedKeys.v10834, maskMove77), (EN.Certificate.SharedKeys.v11130, maskMove86), (EN.Certificate.SharedKeys.v11355, maskMove78), (EN.Certificate.SharedKeys.v11540, maskMove87), (EN.Certificate.SharedKeys.v11695, maskMove79)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-1253235) 33554432, #[(⟨5, 63, 1, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 63, 1, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 247, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 255, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1791, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 957, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01569, maskMove63), (EN.Certificate.SharedKeys.v04288, maskMove88), (EN.Certificate.SharedKeys.v04408, maskMove65), (EN.Certificate.SharedKeys.v06475, maskMove89), (EN.Certificate.SharedKeys.v06877, maskMove67), (EN.Certificate.SharedKeys.v06519, maskMove81), (EN.Certificate.SharedKeys.v06919, maskMove69), (EN.Certificate.SharedKeys.v09232, maskMove83), (EN.Certificate.SharedKeys.v09415, maskMove71), (EN.Certificate.SharedKeys.v07655, maskMove90), (EN.Certificate.SharedKeys.v07956, maskMove73), (EN.Certificate.SharedKeys.v10482, maskMove91), (EN.Certificate.SharedKeys.v10800, maskMove75), (EN.Certificate.SharedKeys.v10540, maskMove85), (EN.Certificate.SharedKeys.v10834, maskMove77), (EN.Certificate.SharedKeys.v11540, maskMove87), (EN.Certificate.SharedKeys.v11695, maskMove79)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-960213) 33554432, #[(⟨5, 63, 1, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 63, 1, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 695, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1791, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01565, maskMove63), (EN.Certificate.SharedKeys.v05237, maskMove92), (EN.Certificate.SharedKeys.v05715, maskMove66), (EN.Certificate.SharedKeys.v06475, maskMove89), (EN.Certificate.SharedKeys.v06877, maskMove67), (EN.Certificate.SharedKeys.v08361, maskMove82), (EN.Certificate.SharedKeys.v08497, maskMove70), (EN.Certificate.SharedKeys.v09232, maskMove83), (EN.Certificate.SharedKeys.v09415, maskMove71), (EN.Certificate.SharedKeys.v09863, maskMove93), (EN.Certificate.SharedKeys.v10118, maskMove74), (EN.Certificate.SharedKeys.v10482, maskMove91), (EN.Certificate.SharedKeys.v10800, maskMove75), (EN.Certificate.SharedKeys.v11130, maskMove86), (EN.Certificate.SharedKeys.v11355, maskMove78), (EN.Certificate.SharedKeys.v11540, maskMove87), (EN.Certificate.SharedKeys.v11695, maskMove79)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-599441) 33554432, #[(⟨5, 63, 1, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 63, 1, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 923, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 927, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01561, maskMove63), (EN.Certificate.SharedKeys.v07136, maskMove94), (EN.Certificate.SharedKeys.v07337, maskMove72), (EN.Certificate.SharedKeys.v07655, maskMove90), (EN.Certificate.SharedKeys.v07956, maskMove73), (EN.Certificate.SharedKeys.v09863, maskMove93), (EN.Certificate.SharedKeys.v10118, maskMove74), (EN.Certificate.SharedKeys.v10482, maskMove91), (EN.Certificate.SharedKeys.v10800, maskMove75), (EN.Certificate.SharedKeys.v09914, maskMove84), (EN.Certificate.SharedKeys.v10147, maskMove76), (EN.Certificate.SharedKeys.v10540, maskMove85), (EN.Certificate.SharedKeys.v10834, maskMove77), (EN.Certificate.SharedKeys.v11130, maskMove86), (EN.Certificate.SharedKeys.v11355, maskMove78), (EN.Certificate.SharedKeys.v11540, maskMove87), (EN.Certificate.SharedKeys.v11695, maskMove79)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-1537) 4194304, #[(⟨6, 695, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05317, maskMove0), (EN.Certificate.SharedKeys.v16318, maskMove95), (EN.Certificate.SharedKeys.v16988, maskMove2), (EN.Certificate.SharedKeys.v17095, maskMove34), (EN.Certificate.SharedKeys.v18585, maskMove4), (EN.Certificate.SharedKeys.v18167, maskMove50), (EN.Certificate.SharedKeys.v18895, maskMove6), (EN.Certificate.SharedKeys.v22006, maskMove36), (EN.Certificate.SharedKeys.v22631, maskMove8), (EN.Certificate.SharedKeys.v18323, maskMove58), (EN.Certificate.SharedKeys.v22299, maskMove10), (EN.Certificate.SharedKeys.v19242, maskMove38), (EN.Certificate.SharedKeys.v22862, maskMove12), (EN.Certificate.SharedKeys.v25707, maskMove52), (EN.Certificate.SharedKeys.v25933, maskMove14), (EN.Certificate.SharedKeys.v26247, maskMove40), (EN.Certificate.SharedKeys.v26939, maskMove16), (EN.Certificate.SharedKeys.v24203, maskMove62), (EN.Certificate.SharedKeys.v24263, maskMove96), (EN.Certificate.SharedKeys.v24829, maskMove42), (EN.Certificate.SharedKeys.v26489, maskMove97), (EN.Certificate.SharedKeys.v26578, maskMove54), (EN.Certificate.SharedKeys.v26699, maskMove22), (EN.Certificate.SharedKeys.v28221, maskMove44), (EN.Certificate.SharedKeys.v28986, maskMove24), (EN.Certificate.SharedKeys.v27583, maskMove60), (EN.Certificate.SharedKeys.v28398, maskMove26), (EN.Certificate.SharedKeys.v27899, maskMove46), (EN.Certificate.SharedKeys.v29067, maskMove28), (EN.Certificate.SharedKeys.v29189, maskMove56), (EN.Certificate.SharedKeys.v29333, maskMove30), (EN.Certificate.SharedKeys.v29477, maskMove48), (EN.Certificate.SharedKeys.v29646, maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (1625925) 67108864, #[(⟨6, 695, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05316, maskMove0), (EN.Certificate.SharedKeys.v16461, maskMove1), (EN.Certificate.SharedKeys.v16988, maskMove2), (EN.Certificate.SharedKeys.v18420, maskMove3), (EN.Certificate.SharedKeys.v18585, maskMove4), (EN.Certificate.SharedKeys.v18499, maskMove5), (EN.Certificate.SharedKeys.v18895, maskMove6), (EN.Certificate.SharedKeys.v22563, maskMove7), (EN.Certificate.SharedKeys.v22631, maskMove8), (EN.Certificate.SharedKeys.v22124, maskMove9), (EN.Certificate.SharedKeys.v22299, maskMove10), (EN.Certificate.SharedKeys.v22774, maskMove11), (EN.Certificate.SharedKeys.v22862, maskMove12), (EN.Certificate.SharedKeys.v25877, maskMove13), (EN.Certificate.SharedKeys.v25933, maskMove14), (EN.Certificate.SharedKeys.v26861, maskMove15), (EN.Certificate.SharedKeys.v26939, maskMove16), (EN.Certificate.SharedKeys.v22259, maskMove17), (EN.Certificate.SharedKeys.v24263, maskMove96), (EN.Certificate.SharedKeys.v25824, maskMove19), (EN.Certificate.SharedKeys.v26489, maskMove97), (EN.Certificate.SharedKeys.v26141, maskMove21), (EN.Certificate.SharedKeys.v26699, maskMove22), (EN.Certificate.SharedKeys.v28940, maskMove23), (EN.Certificate.SharedKeys.v28986, maskMove24), (EN.Certificate.SharedKeys.v28332, maskMove25), (EN.Certificate.SharedKeys.v28398, maskMove26), (EN.Certificate.SharedKeys.v29024, maskMove27), (EN.Certificate.SharedKeys.v29067, maskMove28), (EN.Certificate.SharedKeys.v29255, maskMove29), (EN.Certificate.SharedKeys.v29333, maskMove30), (EN.Certificate.SharedKeys.v29555, maskMove31), (EN.Certificate.SharedKeys.v29646, maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-3564057) 67108864, #[(⟨6, 695, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2923, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05315, maskMove0), (EN.Certificate.SharedKeys.v16888, maskMove33), (EN.Certificate.SharedKeys.v17095, maskMove34), (EN.Certificate.SharedKeys.v18420, maskMove3), (EN.Certificate.SharedKeys.v18585, maskMove4), (EN.Certificate.SharedKeys.v21876, maskMove35), (EN.Certificate.SharedKeys.v22006, maskMove36), (EN.Certificate.SharedKeys.v22563, maskMove7), (EN.Certificate.SharedKeys.v22631, maskMove8), (EN.Certificate.SharedKeys.v19071, maskMove37), (EN.Certificate.SharedKeys.v19242, maskMove38), (EN.Certificate.SharedKeys.v22774, maskMove11), (EN.Certificate.SharedKeys.v22862, maskMove12), (EN.Certificate.SharedKeys.v26181, maskMove39), (EN.Certificate.SharedKeys.v26247, maskMove40), (EN.Certificate.SharedKeys.v26861, maskMove15), (EN.Certificate.SharedKeys.v26939, maskMove16), (EN.Certificate.SharedKeys.v24663, maskMove41), (EN.Certificate.SharedKeys.v24829, maskMove42), (EN.Certificate.SharedKeys.v25824, maskMove19), (EN.Certificate.SharedKeys.v26489, maskMove97), (EN.Certificate.SharedKeys.v28155, maskMove43), (EN.Certificate.SharedKeys.v28221, maskMove44), (EN.Certificate.SharedKeys.v28940, maskMove23), (EN.Certificate.SharedKeys.v28986, maskMove24), (EN.Certificate.SharedKeys.v27833, maskMove45), (EN.Certificate.SharedKeys.v27899, maskMove46), (EN.Certificate.SharedKeys.v29024, maskMove27), (EN.Certificate.SharedKeys.v29067, maskMove28), (EN.Certificate.SharedKeys.v29399, maskMove47), (EN.Certificate.SharedKeys.v29477, maskMove48), (EN.Certificate.SharedKeys.v29555, maskMove31), (EN.Certificate.SharedKeys.v29646, maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (125301) 67108864, #[(⟨6, 695, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6823, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05314, maskMove0), (EN.Certificate.SharedKeys.v17945, maskMove49), (EN.Certificate.SharedKeys.v18167, maskMove50), (EN.Certificate.SharedKeys.v18499, maskMove5), (EN.Certificate.SharedKeys.v18895, maskMove6), (EN.Certificate.SharedKeys.v21876, maskMove35), (EN.Certificate.SharedKeys.v22006, maskMove36), (EN.Certificate.SharedKeys.v22563, maskMove7), (EN.Certificate.SharedKeys.v22631, maskMove8), (EN.Certificate.SharedKeys.v25671, maskMove51), (EN.Certificate.SharedKeys.v25707, maskMove52), (EN.Certificate.SharedKeys.v25877, maskMove13), (EN.Certificate.SharedKeys.v25933, maskMove14), (EN.Certificate.SharedKeys.v26181, maskMove39), (EN.Certificate.SharedKeys.v26247, maskMove40), (EN.Certificate.SharedKeys.v26861, maskMove15), (EN.Certificate.SharedKeys.v26939, maskMove16), (EN.Certificate.SharedKeys.v26007, maskMove53), (EN.Certificate.SharedKeys.v26578, maskMove54), (EN.Certificate.SharedKeys.v26141, maskMove21), (EN.Certificate.SharedKeys.v26699, maskMove22), (EN.Certificate.SharedKeys.v28155, maskMove43), (EN.Certificate.SharedKeys.v28221, maskMove44), (EN.Certificate.SharedKeys.v28940, maskMove23), (EN.Certificate.SharedKeys.v28986, maskMove24), (EN.Certificate.SharedKeys.v29123, maskMove55), (EN.Certificate.SharedKeys.v29189, maskMove56), (EN.Certificate.SharedKeys.v29255, maskMove29), (EN.Certificate.SharedKeys.v29333, maskMove30), (EN.Certificate.SharedKeys.v29399, maskMove47), (EN.Certificate.SharedKeys.v29477, maskMove48), (EN.Certificate.SharedKeys.v29555, maskMove31), (EN.Certificate.SharedKeys.v29646, maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-196313) 33554432, #[(⟨6, 695, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6830, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05313, maskMove0), (EN.Certificate.SharedKeys.v18135, maskMove57), (EN.Certificate.SharedKeys.v18323, maskMove58), (EN.Certificate.SharedKeys.v22124, maskMove9), (EN.Certificate.SharedKeys.v22299, maskMove10), (EN.Certificate.SharedKeys.v19071, maskMove37), (EN.Certificate.SharedKeys.v19242, maskMove38), (EN.Certificate.SharedKeys.v22774, maskMove11), (EN.Certificate.SharedKeys.v22862, maskMove12), (EN.Certificate.SharedKeys.v25671, maskMove51), (EN.Certificate.SharedKeys.v25707, maskMove52), (EN.Certificate.SharedKeys.v25877, maskMove13), (EN.Certificate.SharedKeys.v25933, maskMove14), (EN.Certificate.SharedKeys.v26181, maskMove39), (EN.Certificate.SharedKeys.v26247, maskMove40), (EN.Certificate.SharedKeys.v26861, maskMove15), (EN.Certificate.SharedKeys.v26939, maskMove16), (EN.Certificate.SharedKeys.v27528, maskMove59), (EN.Certificate.SharedKeys.v27583, maskMove60), (EN.Certificate.SharedKeys.v28332, maskMove25), (EN.Certificate.SharedKeys.v28398, maskMove26), (EN.Certificate.SharedKeys.v27833, maskMove45), (EN.Certificate.SharedKeys.v27899, maskMove46), (EN.Certificate.SharedKeys.v29024, maskMove27), (EN.Certificate.SharedKeys.v29067, maskMove28), (EN.Certificate.SharedKeys.v29123, maskMove55), (EN.Certificate.SharedKeys.v29189, maskMove56), (EN.Certificate.SharedKeys.v29255, maskMove29), (EN.Certificate.SharedKeys.v29333, maskMove30), (EN.Certificate.SharedKeys.v29399, maskMove47), (EN.Certificate.SharedKeys.v29477, maskMove48), (EN.Certificate.SharedKeys.v29555, maskMove31), (EN.Certificate.SharedKeys.v29646, maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (766681) 67108864, #[(⟨6, 695, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39526, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05312, maskMove0), (EN.Certificate.SharedKeys.v21846, maskMove61), (EN.Certificate.SharedKeys.v24203, maskMove62), (EN.Certificate.SharedKeys.v22259, maskMove17), (EN.Certificate.SharedKeys.v24263, maskMove96), (EN.Certificate.SharedKeys.v24663, maskMove41), (EN.Certificate.SharedKeys.v24829, maskMove42), (EN.Certificate.SharedKeys.v25824, maskMove19), (EN.Certificate.SharedKeys.v26489, maskMove97), (EN.Certificate.SharedKeys.v26007, maskMove53), (EN.Certificate.SharedKeys.v26578, maskMove54), (EN.Certificate.SharedKeys.v26141, maskMove21), (EN.Certificate.SharedKeys.v26699, maskMove22), (EN.Certificate.SharedKeys.v28155, maskMove43), (EN.Certificate.SharedKeys.v28221, maskMove44), (EN.Certificate.SharedKeys.v28940, maskMove23), (EN.Certificate.SharedKeys.v28986, maskMove24), (EN.Certificate.SharedKeys.v27528, maskMove59), (EN.Certificate.SharedKeys.v27583, maskMove60), (EN.Certificate.SharedKeys.v28332, maskMove25), (EN.Certificate.SharedKeys.v28398, maskMove26), (EN.Certificate.SharedKeys.v27833, maskMove45), (EN.Certificate.SharedKeys.v27899, maskMove46), (EN.Certificate.SharedKeys.v29024, maskMove27), (EN.Certificate.SharedKeys.v29067, maskMove28), (EN.Certificate.SharedKeys.v29123, maskMove55), (EN.Certificate.SharedKeys.v29189, maskMove56), (EN.Certificate.SharedKeys.v29255, maskMove29), (EN.Certificate.SharedKeys.v29333, maskMove30), (EN.Certificate.SharedKeys.v29399, maskMove47), (EN.Certificate.SharedKeys.v29477, maskMove48), (EN.Certificate.SharedKeys.v29555, maskMove31), (EN.Certificate.SharedKeys.v29646, maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05472
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05488

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 3
  source := 119
  destination := 63
  witness := ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 3
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 3
  source := 375
  destination := 223
  witness := ⟨#[2, 0, 1, 3, 4], #[1, 2, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 3
  source := 383
  destination := 255
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 3
  source := 631
  destination := 223
  witness := ⟨#[2, 0, 3, 1, 4], #[1, 3, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 3
  source := 639
  destination := 255
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 3
  source := 887
  destination := 495
  witness := ⟨#[3, 0, 2, 1, 4], #[1, 3, 2, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 3
  source := 895
  destination := 511
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 3
  source := 311
  destination := 187
  witness := ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 3
  source := 319
  destination := 223
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 3
  source := 823
  destination := 254
  witness := ⟨#[3, 2, 1, 0, 4], #[3, 2, 1, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 3
  source := 831
  destination := 495
  witness := ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[1, 0, 3, 2], #[1, 0, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 3
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 3
  source := 575
  destination := 223
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 3
  source := 567
  destination := 187
  witness := ⟨#[2, 1, 3, 0, 4], #[3, 1, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 3
  source := 187
  destination := 187
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 2667
  destination := 695
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 2683
  destination := 763
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 2923
  destination := 955
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 2939
  destination := 1783
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 10859
  destination := 1781
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 10875
  destination := 1789
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 11115
  destination := 5875
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 11131
  destination := 5879
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 19051
  destination := 1885
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 19067
  destination := 5943
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 19307
  destination := 2013
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 19323
  destination := 6007
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 27243
  destination := 6010
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 4
  source := 27259
  destination := 6011
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 4
  source := 27499
  destination := 6014
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 4
  source := 27515
  destination := 6015
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 4
  source := 635
  destination := 635
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 4
  source := 891
  destination := 763
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 4
  source := 8827
  destination := 766
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 4
  source := 9083
  destination := 1789
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 4
  source := 17019
  destination := 5911
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 4
  source := 17275
  destination := 5943
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 4
  source := 25211
  destination := 5949
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 4
  source := 25467
  destination := 6011
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 4
  source := 875
  destination := 695
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 4
  source := 9067
  destination := 1781
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 4
  source := 17259
  destination := 1885
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 4
  source := 25451
  destination := 6010
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 4
  source := 8811
  destination := 758
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 4
  source := 25195
  destination := 5948
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 4
  source := 17003
  destination := 1780
  witness := ⟨#[3, 1, 2, 4, 0, 5], #[4, 1, 2, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 4
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 4
  source := 383
  destination := 255
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 4
  source := 2175
  destination := 703
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 4
  source := 2431
  destination := 767
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 4
  source := 8319
  destination := 703
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 4
  source := 8575
  destination := 767
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 10367
  destination := 1759
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 4
  source := 10623
  destination := 1791
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 4
  source := 16511
  destination := 927
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 16767
  destination := 959
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 18559
  destination := 1887
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 18815
  destination := 1919
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 24703
  destination := 1887
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 24959
  destination := 1919
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 26751
  destination := 2015
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 27007
  destination := 2047
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 8303
  destination := 695
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 8559
  destination := 763
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 10351
  destination := 1751
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 10607
  destination := 1789
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 24687
  destination := 1885
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 24943
  destination := 1917
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 26735
  destination := 2014
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 26991
  destination := 2046
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 367
  destination := 247
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 2415
  destination := 763
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 16751
  destination := 957
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 18799
  destination := 1917
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 2159
  destination := 695
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 18543
  destination := 1885
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 16495
  destination := 923
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 695
  destination := 695
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 2423
  destination := 2423
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 3447
  destination := 2927
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 18807
  destination := 2939
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 19831
  destination := 6895
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 133495
  destination := 6831
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 134519
  destination := 7087
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 149879
  destination := 39535
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 150903
  destination := 39663
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 526711
  destination := 6845
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 527735
  destination := 39543
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 543095
  destination := 7101
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 544119
  destination := 39671
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 657783
  destination := 43823
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 658807
  destination := 43887
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 674167
  destination := 43895
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 675191
  destination := 44015
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 1050999
  destination := 41955
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 1052023
  destination := 41959
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 1067383
  destination := 42223
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 1068407
  destination := 44007
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 5
  source := 1182071
  destination := 44009
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 5
  source := 1183095
  destination := 44011
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 5
  source := 1198455
  destination := 44463
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 5
  source := 1199479
  destination := 44527
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 5
  source := 1575287
  destination := 44343
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 5
  source := 1576311
  destination := 44471
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 5
  source := 1591671
  destination := 44407
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 5
  source := 1592695
  destination := 44535
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 5
  source := 1706359
  destination := 44537
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 5
  source := 1707383
  destination := 44539
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 5
  source := 1722743
  destination := 44541
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 5
  source := 1723767
  destination := 44543
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 5
  source := 3415
  destination := 2547
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 5
  source := 19799
  destination := 6891
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove115 : CheckedMaskMove where
  level := 5
  source := 134487
  destination := 6893
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove116 : CheckedMaskMove where
  level := 5
  source := 150871
  destination := 39659
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove117 : CheckedMaskMove where
  level := 5
  source := 527703
  destination := 39539
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove118 : CheckedMaskMove where
  level := 5
  source := 544087
  destination := 39667
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove119 : CheckedMaskMove where
  level := 5
  source := 658775
  destination := 43885
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove120 : CheckedMaskMove where
  level := 5
  source := 675159
  destination := 44014
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove121 : CheckedMaskMove where
  level := 5
  source := 1051991
  destination := 39542
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove122 : CheckedMaskMove where
  level := 5
  source := 1068375
  destination := 43879
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove123 : CheckedMaskMove where
  level := 5
  source := 1183063
  destination := 43893
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove124 : CheckedMaskMove where
  level := 5
  source := 1199447
  destination := 44526
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove125 : CheckedMaskMove where
  level := 5
  source := 1576279
  destination := 44470
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove126 : CheckedMaskMove where
  level := 5
  source := 1592663
  destination := 44534
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove127 : CheckedMaskMove where
  level := 5
  source := 1707351
  destination := 44538
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove128 : CheckedMaskMove where
  level := 5
  source := 1723735
  destination := 44542
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (1, 3), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-932265) 67108864, #[(⟨4, 31, 1, 4, #[0, 1, 1, 0]⟩, 1), (⟨4, 31, 1, 4, #[0, 2, 1, 0]⟩, -1), (⟨5, 63, 1, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 2, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 5, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 6, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 7, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 6, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 2, 6, #[0, 1, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00672, maskMove0), (EN.Certificate.SharedKeys.v01616, maskMove1), (EN.Certificate.SharedKeys.v01829, maskMove2), (EN.Certificate.SharedKeys.v02977, maskMove3), (EN.Certificate.SharedKeys.v03435, maskMove4), (EN.Certificate.SharedKeys.v02920, maskMove5), (EN.Certificate.SharedKeys.v03438, maskMove6), (EN.Certificate.SharedKeys.v03600, maskMove7), (EN.Certificate.SharedKeys.v03755, maskMove8)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (1, 3), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-126833) 33554432, #[(⟨4, 31, 1, 4, #[0, 1, 1, 0]⟩, 1), (⟨4, 31, 1, 4, #[0, 1, 2, 0]⟩, -1), (⟨5, 187, 0, 7, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 2, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 7, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 6, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 5, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 495, 0, 7, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 495, 0, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 6, #[0, 1, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00669, maskMove0), (EN.Certificate.SharedKeys.v02146, maskMove9), (EN.Certificate.SharedKeys.v02916, maskMove10), (EN.Certificate.SharedKeys.v02977, maskMove3), (EN.Certificate.SharedKeys.v03435, maskMove4), (EN.Certificate.SharedKeys.v03173, maskMove11), (EN.Certificate.SharedKeys.v03594, maskMove12), (EN.Certificate.SharedKeys.v03600, maskMove7), (EN.Certificate.SharedKeys.v03755, maskMove8)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (1, 3), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-129781) 16777216, #[(⟨4, 31, 1, 4, #[0, 1, 1, 0]⟩, 1), (⟨4, 31, 1, 4, #[1, 1, 0, 1]⟩, -1), (⟨5, 63, 1, 5, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 127, 1, 5, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 7, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 6, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 223, 2, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 255, 1, 6, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 0, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 6, #[0, 1, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00675, maskMove13), (EN.Certificate.SharedKeys.v01612, maskMove14), (EN.Certificate.SharedKeys.v01829, maskMove2), (EN.Certificate.SharedKeys.v02916, maskMove10), (EN.Certificate.SharedKeys.v03435, maskMove4), (EN.Certificate.SharedKeys.v02966, maskMove15), (EN.Certificate.SharedKeys.v03438, maskMove6), (EN.Certificate.SharedKeys.v03594, maskMove12), (EN.Certificate.SharedKeys.v03755, maskMove8)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (1, 3), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-1095629) 33554432, #[(⟨4, 31, 1, 4, #[0, 1, 1, 0]⟩, 1), (⟨4, 31, 1, 4, #[0, 1, 1, 1]⟩, -1), (⟨5, 187, 0, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 5, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 495, 0, 7, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 2, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 255, 1, 6, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 0, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 6, #[0, 1, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00668, maskMove0), (EN.Certificate.SharedKeys.v02140, maskMove16), (EN.Certificate.SharedKeys.v02966, maskMove15), (EN.Certificate.SharedKeys.v02920, maskMove5), (EN.Certificate.SharedKeys.v03438, maskMove6), (EN.Certificate.SharedKeys.v03173, maskMove11), (EN.Certificate.SharedKeys.v03594, maskMove12), (EN.Certificate.SharedKeys.v03600, maskMove7), (EN.Certificate.SharedKeys.v03755, maskMove8)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (2, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-264865) 8388608, #[(⟨5, 187, 0, 7, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 187, 0, 7, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 695, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 5, 12, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02137, maskMove17), (EN.Certificate.SharedKeys.v05324, maskMove18), (EN.Certificate.SharedKeys.v06492, maskMove19), (EN.Certificate.SharedKeys.v07520, maskMove20), (EN.Certificate.SharedKeys.v08967, maskMove21), (EN.Certificate.SharedKeys.v08731, maskMove22), (EN.Certificate.SharedKeys.v09242, maskMove23), (EN.Certificate.SharedKeys.v12053, maskMove24), (EN.Certificate.SharedKeys.v12178, maskMove25), (EN.Certificate.SharedKeys.v09959, maskMove26), (EN.Certificate.SharedKeys.v12700, maskMove27), (EN.Certificate.SharedKeys.v11031, maskMove28), (EN.Certificate.SharedKeys.v13441, maskMove29), (EN.Certificate.SharedKeys.v13549, maskMove30), (EN.Certificate.SharedKeys.v13752, maskMove31), (EN.Certificate.SharedKeys.v14002, maskMove32), (EN.Certificate.SharedKeys.v14278, maskMove33)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (2, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-84447) 4194304, #[(⟨5, 187, 0, 7, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 187, 0, 7, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 635, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 12, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02146, maskMove17), (EN.Certificate.SharedKeys.v04593, maskMove34), (EN.Certificate.SharedKeys.v06456, maskMove35), (EN.Certificate.SharedKeys.v06492, maskMove19), (EN.Certificate.SharedKeys.v08967, maskMove21), (EN.Certificate.SharedKeys.v06692, maskMove36), (EN.Certificate.SharedKeys.v09213, maskMove37), (EN.Certificate.SharedKeys.v09242, maskMove23), (EN.Certificate.SharedKeys.v12178, maskMove25), (EN.Certificate.SharedKeys.v12404, maskMove38), (EN.Certificate.SharedKeys.v12669, maskMove39), (EN.Certificate.SharedKeys.v12700, maskMove27), (EN.Certificate.SharedKeys.v13441, maskMove29), (EN.Certificate.SharedKeys.v12917, maskMove40), (EN.Certificate.SharedKeys.v13717, maskMove41), (EN.Certificate.SharedKeys.v13752, maskMove31), (EN.Certificate.SharedKeys.v14278, maskMove33)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (2, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (24233) 33554432, #[(⟨5, 187, 0, 7, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 187, 0, 7, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 695, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 5, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 12, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02141, maskMove17), (EN.Certificate.SharedKeys.v05259, maskMove42), (EN.Certificate.SharedKeys.v06456, maskMove35), (EN.Certificate.SharedKeys.v07520, maskMove20), (EN.Certificate.SharedKeys.v08967, maskMove21), (EN.Certificate.SharedKeys.v08701, maskMove43), (EN.Certificate.SharedKeys.v09213, maskMove37), (EN.Certificate.SharedKeys.v12053, maskMove24), (EN.Certificate.SharedKeys.v12178, maskMove25), (EN.Certificate.SharedKeys.v09888, maskMove44), (EN.Certificate.SharedKeys.v12669, maskMove39), (EN.Certificate.SharedKeys.v11031, maskMove28), (EN.Certificate.SharedKeys.v13441, maskMove29), (EN.Certificate.SharedKeys.v13514, maskMove45), (EN.Certificate.SharedKeys.v13717, maskMove41), (EN.Certificate.SharedKeys.v14002, maskMove32), (EN.Certificate.SharedKeys.v14278, maskMove33)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (2, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-18151) 33554432, #[(⟨5, 187, 0, 7, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 187, 0, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 758, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 5, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 12, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02136, maskMove17), (EN.Certificate.SharedKeys.v05848, maskMove46), (EN.Certificate.SharedKeys.v06692, maskMove36), (EN.Certificate.SharedKeys.v08701, maskMove43), (EN.Certificate.SharedKeys.v09213, maskMove37), (EN.Certificate.SharedKeys.v08731, maskMove22), (EN.Certificate.SharedKeys.v09242, maskMove23), (EN.Certificate.SharedKeys.v12053, maskMove24), (EN.Certificate.SharedKeys.v12178, maskMove25), (EN.Certificate.SharedKeys.v12787, maskMove47), (EN.Certificate.SharedKeys.v12917, maskMove40), (EN.Certificate.SharedKeys.v13514, maskMove45), (EN.Certificate.SharedKeys.v13717, maskMove41), (EN.Certificate.SharedKeys.v13549, maskMove30), (EN.Certificate.SharedKeys.v13752, maskMove31), (EN.Certificate.SharedKeys.v14002, maskMove32), (EN.Certificate.SharedKeys.v14278, maskMove33)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (2, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-190853) 16777216, #[(⟨5, 187, 0, 7, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 187, 0, 7, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1780, 6, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 5, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 12, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02135, maskMove17), (EN.Certificate.SharedKeys.v08640, maskMove48), (EN.Certificate.SharedKeys.v12404, maskMove38), (EN.Certificate.SharedKeys.v09888, maskMove44), (EN.Certificate.SharedKeys.v12669, maskMove39), (EN.Certificate.SharedKeys.v09959, maskMove26), (EN.Certificate.SharedKeys.v12700, maskMove27), (EN.Certificate.SharedKeys.v11031, maskMove28), (EN.Certificate.SharedKeys.v13441, maskMove29), (EN.Certificate.SharedKeys.v12787, maskMove47), (EN.Certificate.SharedKeys.v12917, maskMove40), (EN.Certificate.SharedKeys.v13514, maskMove45), (EN.Certificate.SharedKeys.v13717, maskMove41), (EN.Certificate.SharedKeys.v13549, maskMove30), (EN.Certificate.SharedKeys.v13752, maskMove31), (EN.Certificate.SharedKeys.v14002, maskMove32), (EN.Certificate.SharedKeys.v14278, maskMove33)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-187455) 8388608, #[(⟨5, 63, 1, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 63, 1, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 127, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 255, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1759, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1791, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 927, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01616, maskMove14), (EN.Certificate.SharedKeys.v04176, maskMove49), (EN.Certificate.SharedKeys.v04421, maskMove50), (EN.Certificate.SharedKeys.v05736, maskMove51), (EN.Certificate.SharedKeys.v06898, maskMove52), (EN.Certificate.SharedKeys.v05764, maskMove53), (EN.Certificate.SharedKeys.v06926, maskMove54), (EN.Certificate.SharedKeys.v08511, maskMove55), (EN.Certificate.SharedKeys.v09434, maskMove56), (EN.Certificate.SharedKeys.v07374, maskMove57), (EN.Certificate.SharedKeys.v08009, maskMove58), (EN.Certificate.SharedKeys.v10132, maskMove59), (EN.Certificate.SharedKeys.v10819, maskMove60), (EN.Certificate.SharedKeys.v10167, maskMove61), (EN.Certificate.SharedKeys.v10861, maskMove62), (EN.Certificate.SharedKeys.v11390, maskMove63), (EN.Certificate.SharedKeys.v11727, maskMove64)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-999629) 67108864, #[(⟨5, 63, 1, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 63, 1, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 695, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1791, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01604, maskMove14), (EN.Certificate.SharedKeys.v05323, maskMove65), (EN.Certificate.SharedKeys.v05764, maskMove53), (EN.Certificate.SharedKeys.v06526, maskMove66), (EN.Certificate.SharedKeys.v06926, maskMove54), (EN.Certificate.SharedKeys.v08382, maskMove67), (EN.Certificate.SharedKeys.v08511, maskMove55), (EN.Certificate.SharedKeys.v09253, maskMove68), (EN.Certificate.SharedKeys.v09434, maskMove56), (EN.Certificate.SharedKeys.v09956, maskMove69), (EN.Certificate.SharedKeys.v10167, maskMove61), (EN.Certificate.SharedKeys.v10596, maskMove70), (EN.Certificate.SharedKeys.v10861, maskMove62), (EN.Certificate.SharedKeys.v11165, maskMove71), (EN.Certificate.SharedKeys.v11390, maskMove63), (EN.Certificate.SharedKeys.v11572, maskMove72), (EN.Certificate.SharedKeys.v11727, maskMove64)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-543699) 67108864, #[(⟨5, 63, 1, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 63, 1, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 247, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 255, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1791, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 957, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01611, maskMove14), (EN.Certificate.SharedKeys.v04299, maskMove73), (EN.Certificate.SharedKeys.v04421, maskMove50), (EN.Certificate.SharedKeys.v06496, maskMove74), (EN.Certificate.SharedKeys.v06898, maskMove52), (EN.Certificate.SharedKeys.v06526, maskMove66), (EN.Certificate.SharedKeys.v06926, maskMove54), (EN.Certificate.SharedKeys.v09253, maskMove68), (EN.Certificate.SharedKeys.v09434, maskMove56), (EN.Certificate.SharedKeys.v07697, maskMove75), (EN.Certificate.SharedKeys.v08009, maskMove58), (EN.Certificate.SharedKeys.v10510, maskMove76), (EN.Certificate.SharedKeys.v10819, maskMove60), (EN.Certificate.SharedKeys.v10596, maskMove70), (EN.Certificate.SharedKeys.v10861, maskMove62), (EN.Certificate.SharedKeys.v11572, maskMove72), (EN.Certificate.SharedKeys.v11727, maskMove64)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-875663) 33554432, #[(⟨5, 63, 1, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 63, 1, 5, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 695, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1791, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01607, maskMove14), (EN.Certificate.SharedKeys.v05258, maskMove77), (EN.Certificate.SharedKeys.v05736, maskMove51), (EN.Certificate.SharedKeys.v06496, maskMove74), (EN.Certificate.SharedKeys.v06898, maskMove52), (EN.Certificate.SharedKeys.v08382, maskMove67), (EN.Certificate.SharedKeys.v08511, maskMove55), (EN.Certificate.SharedKeys.v09253, maskMove68), (EN.Certificate.SharedKeys.v09434, maskMove56), (EN.Certificate.SharedKeys.v09884, maskMove78), (EN.Certificate.SharedKeys.v10132, maskMove59), (EN.Certificate.SharedKeys.v10510, maskMove76), (EN.Certificate.SharedKeys.v10819, maskMove60), (EN.Certificate.SharedKeys.v11165, maskMove71), (EN.Certificate.SharedKeys.v11390, maskMove63), (EN.Certificate.SharedKeys.v11572, maskMove72), (EN.Certificate.SharedKeys.v11727, maskMove64)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-2081165) 67108864, #[(⟨5, 63, 1, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 63, 1, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 923, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 927, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01603, maskMove14), (EN.Certificate.SharedKeys.v07176, maskMove79), (EN.Certificate.SharedKeys.v07374, maskMove57), (EN.Certificate.SharedKeys.v07697, maskMove75), (EN.Certificate.SharedKeys.v08009, maskMove58), (EN.Certificate.SharedKeys.v09884, maskMove78), (EN.Certificate.SharedKeys.v10132, maskMove59), (EN.Certificate.SharedKeys.v10510, maskMove76), (EN.Certificate.SharedKeys.v10819, maskMove60), (EN.Certificate.SharedKeys.v09956, maskMove69), (EN.Certificate.SharedKeys.v10167, maskMove61), (EN.Certificate.SharedKeys.v10596, maskMove70), (EN.Certificate.SharedKeys.v10861, maskMove62), (EN.Certificate.SharedKeys.v11165, maskMove71), (EN.Certificate.SharedKeys.v11390, maskMove63), (EN.Certificate.SharedKeys.v11572, maskMove72), (EN.Certificate.SharedKeys.v11727, maskMove64)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-715199) 67108864, #[(⟨6, 695, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05324, maskMove80), (EN.Certificate.SharedKeys.v16319, maskMove81), (EN.Certificate.SharedKeys.v16989, maskMove82), (EN.Certificate.SharedKeys.v17096, maskMove83), (EN.Certificate.SharedKeys.v18586, maskMove84), (EN.Certificate.SharedKeys.v18168, maskMove85), (EN.Certificate.SharedKeys.v18896, maskMove86), (EN.Certificate.SharedKeys.v22007, maskMove87), (EN.Certificate.SharedKeys.v22632, maskMove88), (EN.Certificate.SharedKeys.v18324, maskMove89), (EN.Certificate.SharedKeys.v22300, maskMove90), (EN.Certificate.SharedKeys.v19243, maskMove91), (EN.Certificate.SharedKeys.v22863, maskMove92), (EN.Certificate.SharedKeys.v25708, maskMove93), (EN.Certificate.SharedKeys.v25935, maskMove94), (EN.Certificate.SharedKeys.v26251, maskMove95), (EN.Certificate.SharedKeys.v26944, maskMove96), (EN.Certificate.SharedKeys.v24187, maskMove97), (EN.Certificate.SharedKeys.v24249, maskMove98), (EN.Certificate.SharedKeys.v24836, maskMove99), (EN.Certificate.SharedKeys.v26472, maskMove100), (EN.Certificate.SharedKeys.v26555, maskMove101), (EN.Certificate.SharedKeys.v26676, maskMove102), (EN.Certificate.SharedKeys.v28225, maskMove103), (EN.Certificate.SharedKeys.v28989, maskMove104), (EN.Certificate.SharedKeys.v27586, maskMove105), (EN.Certificate.SharedKeys.v28402, maskMove106), (EN.Certificate.SharedKeys.v27903, maskMove107), (EN.Certificate.SharedKeys.v29070, maskMove108), (EN.Certificate.SharedKeys.v29190, maskMove109), (EN.Certificate.SharedKeys.v29334, maskMove110), (EN.Certificate.SharedKeys.v29478, maskMove111), (EN.Certificate.SharedKeys.v29647, maskMove112)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (1064231) 67108864, #[(⟨6, 695, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05323, maskMove80), (EN.Certificate.SharedKeys.v16447, maskMove113), (EN.Certificate.SharedKeys.v16989, maskMove82), (EN.Certificate.SharedKeys.v18415, maskMove114), (EN.Certificate.SharedKeys.v18586, maskMove84), (EN.Certificate.SharedKeys.v18479, maskMove115), (EN.Certificate.SharedKeys.v18896, maskMove86), (EN.Certificate.SharedKeys.v22557, maskMove116), (EN.Certificate.SharedKeys.v22632, maskMove88), (EN.Certificate.SharedKeys.v22125, maskMove117), (EN.Certificate.SharedKeys.v22300, maskMove90), (EN.Certificate.SharedKeys.v22775, maskMove118), (EN.Certificate.SharedKeys.v22863, maskMove92), (EN.Certificate.SharedKeys.v25879, maskMove119), (EN.Certificate.SharedKeys.v25935, maskMove94), (EN.Certificate.SharedKeys.v26866, maskMove120), (EN.Certificate.SharedKeys.v26944, maskMove96), (EN.Certificate.SharedKeys.v22241, maskMove121), (EN.Certificate.SharedKeys.v24249, maskMove98), (EN.Certificate.SharedKeys.v25798, maskMove122), (EN.Certificate.SharedKeys.v26472, maskMove100), (EN.Certificate.SharedKeys.v26127, maskMove123), (EN.Certificate.SharedKeys.v26676, maskMove102), (EN.Certificate.SharedKeys.v28943, maskMove124), (EN.Certificate.SharedKeys.v28989, maskMove104), (EN.Certificate.SharedKeys.v28336, maskMove125), (EN.Certificate.SharedKeys.v28402, maskMove106), (EN.Certificate.SharedKeys.v29027, maskMove126), (EN.Certificate.SharedKeys.v29070, maskMove108), (EN.Certificate.SharedKeys.v29256, maskMove127), (EN.Certificate.SharedKeys.v29334, maskMove110), (EN.Certificate.SharedKeys.v29556, maskMove128), (EN.Certificate.SharedKeys.v29647, maskMove112)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05488
end
