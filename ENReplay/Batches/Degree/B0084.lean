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
public import ENReplay.Keys.P031

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows05376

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
  source := 567
  destination := 187
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 3
  source := 575
  destination := 223
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 3
  source := 631
  destination := 223
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 3
  source := 639
  destination := 255
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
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
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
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
  source := 119
  destination := 63
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 3
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 3
  source := 375
  destination := 223
  witness := ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 3
  source := 383
  destination := 255
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 3
  source := 311
  destination := 187
  witness := ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 3
  source := 319
  destination := 223
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 3
  source := 187
  destination := 187
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 875
  destination := 695
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 4
  source := 891
  destination := 763
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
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
  source := 2939
  destination := 1783
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 9067
  destination := 1781
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 9083
  destination := 1789
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 11115
  destination := 5875
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 11131
  destination := 5879
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 17259
  destination := 1885
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 17275
  destination := 5943
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 19307
  destination := 2013
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 19323
  destination := 6007
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 25451
  destination := 6010
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 25467
  destination := 6011
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 27499
  destination := 6014
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 4
  source := 27515
  destination := 6015
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 4
  source := 635
  destination := 635
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 4
  source := 2683
  destination := 763
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 4
  source := 8827
  destination := 766
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 4
  source := 10875
  destination := 1789
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 4
  source := 17019
  destination := 5911
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 4
  source := 19067
  destination := 5943
  witness := ⟨#[2, 1, 0, 5, 4, 3], #[2, 1, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 4
  source := 25211
  destination := 5949
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 4
  source := 27259
  destination := 6011
  witness := ⟨#[1, 3, 2, 4, 5, 0], #[5, 0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 4
  source := 2667
  destination := 695
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 4
  source := 10859
  destination := 1781
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 4
  source := 19051
  destination := 1885
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 4
  source := 27243
  destination := 6010
  witness := ⟨#[1, 3, 2, 4, 5, 0], #[5, 0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 4
  source := 8811
  destination := 758
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 4
  source := 25195
  destination := 5948
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 4
  source := 17003
  destination := 1780
  witness := ⟨#[3, 1, 2, 4, 0, 5], #[4, 1, 2, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 3
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 4
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 4
  source := 383
  destination := 255
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 4
  source := 2175
  destination := 703
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 4
  source := 2431
  destination := 767
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 4
  source := 8319
  destination := 703
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 4
  source := 8575
  destination := 767
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 4
  source := 10367
  destination := 1759
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 10623
  destination := 1791
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 4
  source := 16511
  destination := 927
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 4
  source := 16767
  destination := 959
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 18559
  destination := 1887
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 18815
  destination := 1919
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 24703
  destination := 1887
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 24959
  destination := 1919
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 26751
  destination := 2015
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 27007
  destination := 2047
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 8303
  destination := 695
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 8559
  destination := 763
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 10351
  destination := 1751
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 10607
  destination := 1789
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 24687
  destination := 1885
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 24943
  destination := 1917
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 26735
  destination := 2014
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 26991
  destination := 2046
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 367
  destination := 247
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 2415
  destination := 763
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 16751
  destination := 957
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 18799
  destination := 1917
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 2159
  destination := 695
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 18543
  destination := 1885
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 16495
  destination := 923
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 695
  destination := 695
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 2423
  destination := 2423
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 3447
  destination := 2927
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 18807
  destination := 2939
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 19831
  destination := 6895
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 133495
  destination := 6831
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 134519
  destination := 7087
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 149879
  destination := 39535
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 150903
  destination := 39663
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 526711
  destination := 6845
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 527735
  destination := 39543
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 543095
  destination := 7101
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 544119
  destination := 39671
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 657783
  destination := 43823
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 658807
  destination := 43887
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 674167
  destination := 43895
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 675191
  destination := 44015
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 1050999
  destination := 41955
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 1052023
  destination := 41959
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 1067383
  destination := 42223
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 1068407
  destination := 44007
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 1182071
  destination := 44009
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 5
  source := 1183095
  destination := 44011
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 5
  source := 1198455
  destination := 44463
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 5
  source := 1199479
  destination := 44527
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 5
  source := 1575287
  destination := 44343
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 5
  source := 1576311
  destination := 44471
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 5
  source := 1591671
  destination := 44407
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 5
  source := 1592695
  destination := 44535
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 5
  source := 1706359
  destination := 44537
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 5
  source := 1707383
  destination := 44539
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 5
  source := 1722743
  destination := 44541
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 5
  source := 1723767
  destination := 44543
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 5
  source := 3415
  destination := 2547
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 5
  source := 19799
  destination := 6891
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 5
  source := 134487
  destination := 6893
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove115 : CheckedMaskMove where
  level := 5
  source := 150871
  destination := 39659
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove116 : CheckedMaskMove where
  level := 5
  source := 527703
  destination := 39539
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove117 : CheckedMaskMove where
  level := 5
  source := 544087
  destination := 39667
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove118 : CheckedMaskMove where
  level := 5
  source := 658775
  destination := 43885
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove119 : CheckedMaskMove where
  level := 5
  source := 675159
  destination := 44014
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove120 : CheckedMaskMove where
  level := 5
  source := 1051991
  destination := 39542
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove121 : CheckedMaskMove where
  level := 5
  source := 1068375
  destination := 43879
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove122 : CheckedMaskMove where
  level := 5
  source := 1183063
  destination := 43893
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove123 : CheckedMaskMove where
  level := 5
  source := 1199447
  destination := 44526
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove124 : CheckedMaskMove where
  level := 5
  source := 1576279
  destination := 44470
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove125 : CheckedMaskMove where
  level := 5
  source := 1592663
  destination := 44534
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove126 : CheckedMaskMove where
  level := 5
  source := 1707351
  destination := 44538
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove127 : CheckedMaskMove where
  level := 5
  source := 1723735
  destination := 44542
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove128 : CheckedMaskMove where
  level := 5
  source := 18775
  destination := 2923
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove129 : CheckedMaskMove where
  level := 5
  source := 149847
  destination := 39527
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove130 : CheckedMaskMove where
  level := 5
  source := 543063
  destination := 7093
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove131 : CheckedMaskMove where
  level := 5
  source := 674135
  destination := 43894
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove132 : CheckedMaskMove where
  level := 5
  source := 1067351
  destination := 42219
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove133 : CheckedMaskMove where
  level := 5
  source := 1198423
  destination := 44462
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove134 : CheckedMaskMove where
  level := 5
  source := 1591639
  destination := 44406
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove135 : CheckedMaskMove where
  level := 5
  source := 1722711
  destination := 44540
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 1), (0, 2), #[1, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-223435) 16777216, #[(⟨4, 31, 0, 1, #[1, 0, 0, 1]⟩, 1), (⟨4, 31, 0, 1, #[1, 0, 0, 2]⟩, -1), (⟨5, 187, 4, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 255, 0, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 7, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 495, 0, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 0, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 511, 0, 2, #[1, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00562, maskMove0), (EN.Certificate.SharedKeys.v02237, maskMove1), (EN.Certificate.SharedKeys.v02858, maskMove2), (EN.Certificate.SharedKeys.v02895, maskMove3), (EN.Certificate.SharedKeys.v03320, maskMove4), (EN.Certificate.SharedKeys.v03210, maskMove5), (EN.Certificate.SharedKeys.v03558, maskMove6), (EN.Certificate.SharedKeys.v03572, maskMove7), (EN.Certificate.SharedKeys.v03681, maskMove8)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 1), (0, 2), #[1, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-799957) 33554432, #[(⟨4, 31, 0, 1, #[1, 0, 0, 1]⟩, 1), (⟨4, 31, 0, 1, #[1, 1, 0, 1]⟩, -1), (⟨5, 63, 0, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 127, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 6, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 255, 0, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 255, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 0, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 511, 0, 2, #[1, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00567, maskMove0), (EN.Certificate.SharedKeys.v01511, maskMove9), (EN.Certificate.SharedKeys.v01771, maskMove10), (EN.Certificate.SharedKeys.v02872, maskMove11), (EN.Certificate.SharedKeys.v03302, maskMove12), (EN.Certificate.SharedKeys.v02895, maskMove3), (EN.Certificate.SharedKeys.v03320, maskMove4), (EN.Certificate.SharedKeys.v03572, maskMove7), (EN.Certificate.SharedKeys.v03681, maskMove8)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 1), (0, 2), #[1, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-547493) 33554432, #[(⟨4, 31, 0, 1, #[1, 0, 0, 1]⟩, 1), (⟨4, 31, 0, 1, #[1, 0, 1, 1]⟩, -1), (⟨5, 187, 0, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 7, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 495, 0, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 255, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 0, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 511, 0, 2, #[1, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00564, maskMove0), (EN.Certificate.SharedKeys.v02098, maskMove13), (EN.Certificate.SharedKeys.v02816, maskMove14), (EN.Certificate.SharedKeys.v02872, maskMove11), (EN.Certificate.SharedKeys.v03302, maskMove12), (EN.Certificate.SharedKeys.v03210, maskMove5), (EN.Certificate.SharedKeys.v03558, maskMove6), (EN.Certificate.SharedKeys.v03572, maskMove7), (EN.Certificate.SharedKeys.v03681, maskMove8)]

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
  replayPatternAt 3 ⟨187, (1, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-2395333) 67108864, #[(⟨5, 187, 4, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 187, 4, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 695, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02232, maskMove15), (EN.Certificate.SharedKeys.v05275, maskMove16), (EN.Certificate.SharedKeys.v06597, maskMove17), (EN.Certificate.SharedKeys.v07491, maskMove18), (EN.Certificate.SharedKeys.v09046, maskMove19), (EN.Certificate.SharedKeys.v08815, maskMove20), (EN.Certificate.SharedKeys.v09309, maskMove21), (EN.Certificate.SharedKeys.v12094, maskMove22), (EN.Certificate.SharedKeys.v12215, maskMove23), (EN.Certificate.SharedKeys.v09826, maskMove24), (EN.Certificate.SharedKeys.v12613, maskMove25), (EN.Certificate.SharedKeys.v10988, maskMove26), (EN.Certificate.SharedKeys.v13406, maskMove27), (EN.Certificate.SharedKeys.v13609, maskMove28), (EN.Certificate.SharedKeys.v13812, maskMove29), (EN.Certificate.SharedKeys.v14035, maskMove30), (EN.Certificate.SharedKeys.v14311, maskMove31)]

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
  replayPatternAt 3 ⟨187, (1, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (6897) 4194304, #[(⟨5, 187, 4, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 187, 4, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 635, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02237, maskMove15), (EN.Certificate.SharedKeys.v04629, maskMove32), (EN.Certificate.SharedKeys.v06597, maskMove17), (EN.Certificate.SharedKeys.v06610, maskMove33), (EN.Certificate.SharedKeys.v09046, maskMove19), (EN.Certificate.SharedKeys.v06790, maskMove34), (EN.Certificate.SharedKeys.v09309, maskMove21), (EN.Certificate.SharedKeys.v09334, maskMove35), (EN.Certificate.SharedKeys.v12215, maskMove23), (EN.Certificate.SharedKeys.v12432, maskMove36), (EN.Certificate.SharedKeys.v12613, maskMove25), (EN.Certificate.SharedKeys.v12626, maskMove37), (EN.Certificate.SharedKeys.v13406, maskMove27), (EN.Certificate.SharedKeys.v13020, maskMove38), (EN.Certificate.SharedKeys.v13812, maskMove29), (EN.Certificate.SharedKeys.v13817, maskMove39), (EN.Certificate.SharedKeys.v14311, maskMove31)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨187, (1, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-26517) 33554432, #[(⟨5, 187, 4, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 187, 4, 5, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 695, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02231, maskMove15), (EN.Certificate.SharedKeys.v05301, maskMove40), (EN.Certificate.SharedKeys.v06610, maskMove33), (EN.Certificate.SharedKeys.v07491, maskMove18), (EN.Certificate.SharedKeys.v09046, maskMove19), (EN.Certificate.SharedKeys.v08855, maskMove41), (EN.Certificate.SharedKeys.v09334, maskMove35), (EN.Certificate.SharedKeys.v12094, maskMove22), (EN.Certificate.SharedKeys.v12215, maskMove23), (EN.Certificate.SharedKeys.v09839, maskMove42), (EN.Certificate.SharedKeys.v12626, maskMove37), (EN.Certificate.SharedKeys.v10988, maskMove26), (EN.Certificate.SharedKeys.v13406, maskMove27), (EN.Certificate.SharedKeys.v13614, maskMove43), (EN.Certificate.SharedKeys.v13817, maskMove39), (EN.Certificate.SharedKeys.v14035, maskMove30), (EN.Certificate.SharedKeys.v14311, maskMove31)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨187, (1, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-405975) 33554432, #[(⟨5, 187, 4, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 187, 4, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 758, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02230, maskMove15), (EN.Certificate.SharedKeys.v05861, maskMove44), (EN.Certificate.SharedKeys.v06790, maskMove34), (EN.Certificate.SharedKeys.v08815, maskMove20), (EN.Certificate.SharedKeys.v09309, maskMove21), (EN.Certificate.SharedKeys.v08855, maskMove41), (EN.Certificate.SharedKeys.v09334, maskMove35), (EN.Certificate.SharedKeys.v12094, maskMove22), (EN.Certificate.SharedKeys.v12215, maskMove23), (EN.Certificate.SharedKeys.v12792, maskMove45), (EN.Certificate.SharedKeys.v13020, maskMove38), (EN.Certificate.SharedKeys.v13609, maskMove28), (EN.Certificate.SharedKeys.v13812, maskMove29), (EN.Certificate.SharedKeys.v13614, maskMove43), (EN.Certificate.SharedKeys.v13817, maskMove39), (EN.Certificate.SharedKeys.v14035, maskMove30), (EN.Certificate.SharedKeys.v14311, maskMove31)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨187, (1, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-2529805) 67108864, #[(⟨5, 187, 4, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 187, 4, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 1780, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02229, maskMove15), (EN.Certificate.SharedKeys.v08614, maskMove46), (EN.Certificate.SharedKeys.v12432, maskMove36), (EN.Certificate.SharedKeys.v09826, maskMove24), (EN.Certificate.SharedKeys.v12613, maskMove25), (EN.Certificate.SharedKeys.v09839, maskMove42), (EN.Certificate.SharedKeys.v12626, maskMove37), (EN.Certificate.SharedKeys.v10988, maskMove26), (EN.Certificate.SharedKeys.v13406, maskMove27), (EN.Certificate.SharedKeys.v12792, maskMove45), (EN.Certificate.SharedKeys.v13020, maskMove38), (EN.Certificate.SharedKeys.v13609, maskMove28), (EN.Certificate.SharedKeys.v13812, maskMove29), (EN.Certificate.SharedKeys.v13614, maskMove43), (EN.Certificate.SharedKeys.v13817, maskMove39), (EN.Certificate.SharedKeys.v14035, maskMove30), (EN.Certificate.SharedKeys.v14311, maskMove31)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-1499317) 67108864, #[(⟨5, 63, 0, 1, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 63, 0, 1, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 127, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 255, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1759, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1791, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 927, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01479, maskMove47), (EN.Certificate.SharedKeys.v04134, maskMove48), (EN.Certificate.SharedKeys.v04379, maskMove49), (EN.Certificate.SharedKeys.v05695, maskMove50), (EN.Certificate.SharedKeys.v06819, maskMove51), (EN.Certificate.SharedKeys.v05709, maskMove52), (EN.Certificate.SharedKeys.v06827, maskMove53), (EN.Certificate.SharedKeys.v08491, maskMove54), (EN.Certificate.SharedKeys.v09371, maskMove55), (EN.Certificate.SharedKeys.v07309, maskMove56), (EN.Certificate.SharedKeys.v07886, maskMove57), (EN.Certificate.SharedKeys.v10064, maskMove58), (EN.Certificate.SharedKeys.v10739, maskMove59), (EN.Certificate.SharedKeys.v10080, maskMove60), (EN.Certificate.SharedKeys.v10755, maskMove61), (EN.Certificate.SharedKeys.v11309, maskMove62), (EN.Certificate.SharedKeys.v11644, maskMove63)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-68987) 8388608, #[(⟨5, 63, 0, 1, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 63, 0, 1, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 695, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1791, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01467, maskMove47), (EN.Certificate.SharedKeys.v05274, maskMove64), (EN.Certificate.SharedKeys.v05709, maskMove52), (EN.Certificate.SharedKeys.v06421, maskMove65), (EN.Certificate.SharedKeys.v06827, maskMove53), (EN.Certificate.SharedKeys.v08354, maskMove66), (EN.Certificate.SharedKeys.v08491, maskMove54), (EN.Certificate.SharedKeys.v09186, maskMove67), (EN.Certificate.SharedKeys.v09371, maskMove55), (EN.Certificate.SharedKeys.v09823, maskMove68), (EN.Certificate.SharedKeys.v10080, maskMove60), (EN.Certificate.SharedKeys.v10435, maskMove69), (EN.Certificate.SharedKeys.v10755, maskMove61), (EN.Certificate.SharedKeys.v11084, maskMove70), (EN.Certificate.SharedKeys.v11309, maskMove62), (EN.Certificate.SharedKeys.v11489, maskMove71), (EN.Certificate.SharedKeys.v11644, maskMove63)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-339013) 33554432, #[(⟨5, 63, 0, 1, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 63, 0, 1, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 247, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 255, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1791, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 957, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01474, maskMove47), (EN.Certificate.SharedKeys.v04262, maskMove72), (EN.Certificate.SharedKeys.v04379, maskMove49), (EN.Certificate.SharedKeys.v06412, maskMove73), (EN.Certificate.SharedKeys.v06819, maskMove51), (EN.Certificate.SharedKeys.v06421, maskMove65), (EN.Certificate.SharedKeys.v06827, maskMove53), (EN.Certificate.SharedKeys.v09186, maskMove67), (EN.Certificate.SharedKeys.v09371, maskMove55), (EN.Certificate.SharedKeys.v07638, maskMove74), (EN.Certificate.SharedKeys.v07886, maskMove57), (EN.Certificate.SharedKeys.v10419, maskMove75), (EN.Certificate.SharedKeys.v10739, maskMove59), (EN.Certificate.SharedKeys.v10435, maskMove69), (EN.Certificate.SharedKeys.v10755, maskMove61), (EN.Certificate.SharedKeys.v11489, maskMove71), (EN.Certificate.SharedKeys.v11644, maskMove63)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-90909) 67108864, #[(⟨5, 63, 0, 1, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 63, 0, 1, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 695, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1791, 0, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01470, maskMove47), (EN.Certificate.SharedKeys.v05223, maskMove76), (EN.Certificate.SharedKeys.v05695, maskMove50), (EN.Certificate.SharedKeys.v06412, maskMove73), (EN.Certificate.SharedKeys.v06819, maskMove51), (EN.Certificate.SharedKeys.v08354, maskMove66), (EN.Certificate.SharedKeys.v08491, maskMove54), (EN.Certificate.SharedKeys.v09186, maskMove67), (EN.Certificate.SharedKeys.v09371, maskMove55), (EN.Certificate.SharedKeys.v09807, maskMove77), (EN.Certificate.SharedKeys.v10064, maskMove58), (EN.Certificate.SharedKeys.v10419, maskMove75), (EN.Certificate.SharedKeys.v10739, maskMove59), (EN.Certificate.SharedKeys.v11084, maskMove70), (EN.Certificate.SharedKeys.v11309, maskMove62), (EN.Certificate.SharedKeys.v11489, maskMove71), (EN.Certificate.SharedKeys.v11644, maskMove63)]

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
  replayPatternAt 3 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-960307) 33554432, #[(⟨5, 63, 0, 1, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 63, 0, 1, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 923, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 927, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01466, maskMove47), (EN.Certificate.SharedKeys.v07110, maskMove78), (EN.Certificate.SharedKeys.v07309, maskMove56), (EN.Certificate.SharedKeys.v07638, maskMove74), (EN.Certificate.SharedKeys.v07886, maskMove57), (EN.Certificate.SharedKeys.v09807, maskMove77), (EN.Certificate.SharedKeys.v10064, maskMove58), (EN.Certificate.SharedKeys.v10419, maskMove75), (EN.Certificate.SharedKeys.v10739, maskMove59), (EN.Certificate.SharedKeys.v09823, maskMove68), (EN.Certificate.SharedKeys.v10080, maskMove60), (EN.Certificate.SharedKeys.v10435, maskMove69), (EN.Certificate.SharedKeys.v10755, maskMove61), (EN.Certificate.SharedKeys.v11084, maskMove70), (EN.Certificate.SharedKeys.v11309, maskMove62), (EN.Certificate.SharedKeys.v11489, maskMove71), (EN.Certificate.SharedKeys.v11644, maskMove63)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-1262631) 67108864, #[(⟨6, 695, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05275, maskMove79), (EN.Certificate.SharedKeys.v16312, maskMove80), (EN.Certificate.SharedKeys.v16979, maskMove81), (EN.Certificate.SharedKeys.v17082, maskMove82), (EN.Certificate.SharedKeys.v18569, maskMove83), (EN.Certificate.SharedKeys.v18165, maskMove84), (EN.Certificate.SharedKeys.v18894, maskMove85), (EN.Certificate.SharedKeys.v21998, maskMove86), (EN.Certificate.SharedKeys.v22622, maskMove87), (EN.Certificate.SharedKeys.v18301, maskMove88), (EN.Certificate.SharedKeys.v22274, maskMove89), (EN.Certificate.SharedKeys.v19227, maskMove90), (EN.Certificate.SharedKeys.v22845, maskMove91), (EN.Certificate.SharedKeys.v25706, maskMove92), (EN.Certificate.SharedKeys.v25932, maskMove93), (EN.Certificate.SharedKeys.v26229, maskMove94), (EN.Certificate.SharedKeys.v26929, maskMove95), (EN.Certificate.SharedKeys.v24198, maskMove96), (EN.Certificate.SharedKeys.v24259, maskMove97), (EN.Certificate.SharedKeys.v24805, maskMove98), (EN.Certificate.SharedKeys.v26484, maskMove99), (EN.Certificate.SharedKeys.v26577, maskMove100), (EN.Certificate.SharedKeys.v26698, maskMove101), (EN.Certificate.SharedKeys.v28212, maskMove102), (EN.Certificate.SharedKeys.v28977, maskMove103), (EN.Certificate.SharedKeys.v27567, maskMove104), (EN.Certificate.SharedKeys.v28380, maskMove105), (EN.Certificate.SharedKeys.v27881, maskMove106), (EN.Certificate.SharedKeys.v29048, maskMove107), (EN.Certificate.SharedKeys.v29183, maskMove108), (EN.Certificate.SharedKeys.v29327, maskMove109), (EN.Certificate.SharedKeys.v29471, maskMove110), (EN.Certificate.SharedKeys.v29640, maskMove111)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (136115) 67108864, #[(⟨6, 695, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05274, maskMove79), (EN.Certificate.SharedKeys.v16457, maskMove112), (EN.Certificate.SharedKeys.v16979, maskMove81), (EN.Certificate.SharedKeys.v18412, maskMove113), (EN.Certificate.SharedKeys.v18569, maskMove83), (EN.Certificate.SharedKeys.v18498, maskMove114), (EN.Certificate.SharedKeys.v18894, maskMove85), (EN.Certificate.SharedKeys.v22554, maskMove115), (EN.Certificate.SharedKeys.v22622, maskMove87), (EN.Certificate.SharedKeys.v22110, maskMove116), (EN.Certificate.SharedKeys.v22274, maskMove89), (EN.Certificate.SharedKeys.v22756, maskMove117), (EN.Certificate.SharedKeys.v22845, maskMove91), (EN.Certificate.SharedKeys.v25876, maskMove118), (EN.Certificate.SharedKeys.v25932, maskMove93), (EN.Certificate.SharedKeys.v26851, maskMove119), (EN.Certificate.SharedKeys.v26929, maskMove95), (EN.Certificate.SharedKeys.v22266, maskMove120), (EN.Certificate.SharedKeys.v24259, maskMove97), (EN.Certificate.SharedKeys.v25819, maskMove121), (EN.Certificate.SharedKeys.v26484, maskMove99), (EN.Certificate.SharedKeys.v26142, maskMove122), (EN.Certificate.SharedKeys.v26698, maskMove101), (EN.Certificate.SharedKeys.v28931, maskMove123), (EN.Certificate.SharedKeys.v28977, maskMove103), (EN.Certificate.SharedKeys.v28314, maskMove124), (EN.Certificate.SharedKeys.v28380, maskMove105), (EN.Certificate.SharedKeys.v29005, maskMove125), (EN.Certificate.SharedKeys.v29048, maskMove107), (EN.Certificate.SharedKeys.v29249, maskMove126), (EN.Certificate.SharedKeys.v29327, maskMove109), (EN.Certificate.SharedKeys.v29549, maskMove127), (EN.Certificate.SharedKeys.v29640, maskMove111)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (109311) 8388608, #[(⟨6, 695, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2923, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05273, maskMove79), (EN.Certificate.SharedKeys.v16877, maskMove128), (EN.Certificate.SharedKeys.v17082, maskMove82), (EN.Certificate.SharedKeys.v18412, maskMove113), (EN.Certificate.SharedKeys.v18569, maskMove83), (EN.Certificate.SharedKeys.v21868, maskMove129), (EN.Certificate.SharedKeys.v21998, maskMove86), (EN.Certificate.SharedKeys.v22554, maskMove115), (EN.Certificate.SharedKeys.v22622, maskMove87), (EN.Certificate.SharedKeys.v19055, maskMove130), (EN.Certificate.SharedKeys.v19227, maskMove90), (EN.Certificate.SharedKeys.v22756, maskMove117), (EN.Certificate.SharedKeys.v22845, maskMove91), (EN.Certificate.SharedKeys.v26163, maskMove131), (EN.Certificate.SharedKeys.v26229, maskMove94), (EN.Certificate.SharedKeys.v26851, maskMove119), (EN.Certificate.SharedKeys.v26929, maskMove95), (EN.Certificate.SharedKeys.v24651, maskMove132), (EN.Certificate.SharedKeys.v24805, maskMove98), (EN.Certificate.SharedKeys.v25819, maskMove121), (EN.Certificate.SharedKeys.v26484, maskMove99), (EN.Certificate.SharedKeys.v28146, maskMove133), (EN.Certificate.SharedKeys.v28212, maskMove102), (EN.Certificate.SharedKeys.v28931, maskMove123), (EN.Certificate.SharedKeys.v28977, maskMove103), (EN.Certificate.SharedKeys.v27815, maskMove134), (EN.Certificate.SharedKeys.v27881, maskMove106), (EN.Certificate.SharedKeys.v29005, maskMove125), (EN.Certificate.SharedKeys.v29048, maskMove107), (EN.Certificate.SharedKeys.v29393, maskMove135), (EN.Certificate.SharedKeys.v29471, maskMove110), (EN.Certificate.SharedKeys.v29549, maskMove127), (EN.Certificate.SharedKeys.v29640, maskMove111)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05376
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05392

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
  source := 133463
  destination := 6823
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 133495
  destination := 6831
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 134487
  destination := 6893
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 134519
  destination := 7087
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 149847
  destination := 39527
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 149879
  destination := 39535
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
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
  source := 657751
  destination := 43821
  witness := ⟨#[0, 3, 4, 1, 2, 6, 5], #[0, 3, 4, 1, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 657783
  destination := 43823
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 658775
  destination := 43885
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 658807
  destination := 43887
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 674135
  destination := 43894
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 674167
  destination := 43895
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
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
  source := 1182039
  destination := 43889
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1182071
  destination := 44009
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1183063
  destination := 43893
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1183095
  destination := 44011
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1198423
  destination := 44462
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1198455
  destination := 44463
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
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
  level := 5
  source := 526679
  destination := 6830
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 526711
  destination := 6845
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 527703
  destination := 39539
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 527735
  destination := 39543
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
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
  source := 544087
  destination := 39667
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 544119
  destination := 39671
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1575255
  destination := 44342
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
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
  source := 1576279
  destination := 44470
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1576311
  destination := 44471
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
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
  source := 1592663
  destination := 44534
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1592695
  destination := 44535
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1050967
  destination := 39526
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1050999
  destination := 41955
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1051991
  destination := 39542
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1052023
  destination := 41959
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1067351
  destination := 42219
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1067383
  destination := 42223
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1068375
  destination := 43879
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1068407
  destination := 44007
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 3
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 383
  destination := 255
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 2175
  destination := 703
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 2431
  destination := 767
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 8319
  destination := 703
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 8575
  destination := 767
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 10367
  destination := 1759
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 10623
  destination := 1791
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 16511
  destination := 927
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 16767
  destination := 959
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 18559
  destination := 1887
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 18815
  destination := 1919
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 24703
  destination := 1887
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 24959
  destination := 1919
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 26751
  destination := 2015
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 27007
  destination := 2047
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 8303
  destination := 695
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 8559
  destination := 763
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 10351
  destination := 1751
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 10607
  destination := 1789
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 24687
  destination := 1885
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 24943
  destination := 1917
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 26735
  destination := 2014
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 26991
  destination := 2046
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 367
  destination := 247
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 2415
  destination := 763
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 16751
  destination := 957
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 18799
  destination := 1917
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 2159
  destination := 695
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 18543
  destination := 1885
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 16495
  destination := 923
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 2423
  destination := 2423
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 3447
  destination := 2927
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 18807
  destination := 2939
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 19831
  destination := 6895
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 657783
  destination := 43823
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 658807
  destination := 43887
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 3415
  destination := 2547
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 19799
  destination := 6891
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 18775
  destination := 2923
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 133463
  destination := 6823
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 657751
  destination := 43821
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 3
  source := 119
  destination := 63
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 3
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 3
  source := 375
  destination := 223
  witness := ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 3
  source := 383
  destination := 255
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 3
  source := 631
  destination := 223
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 3
  source := 639
  destination := 255
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 3
  source := 887
  destination := 495
  witness := ⟨#[1, 0, 3, 4, 2], #[1, 0, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 3
  source := 895
  destination := 511
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 3
  source := 311
  destination := 187
  witness := ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 3
  source := 319
  destination := 223
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 3
  source := 823
  destination := 254
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 3
  source := 831
  destination := 495
  witness := ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-412169) 33554432, #[(⟨6, 695, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6823, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05272, maskMove0), (EN.Certificate.SharedKeys.v17944, maskMove1), (EN.Certificate.SharedKeys.v18165, maskMove2), (EN.Certificate.SharedKeys.v18498, maskMove3), (EN.Certificate.SharedKeys.v18894, maskMove4), (EN.Certificate.SharedKeys.v21868, maskMove5), (EN.Certificate.SharedKeys.v21998, maskMove6), (EN.Certificate.SharedKeys.v22554, maskMove7), (EN.Certificate.SharedKeys.v22622, maskMove8), (EN.Certificate.SharedKeys.v25670, maskMove9), (EN.Certificate.SharedKeys.v25706, maskMove10), (EN.Certificate.SharedKeys.v25876, maskMove11), (EN.Certificate.SharedKeys.v25932, maskMove12), (EN.Certificate.SharedKeys.v26163, maskMove13), (EN.Certificate.SharedKeys.v26229, maskMove14), (EN.Certificate.SharedKeys.v26851, maskMove15), (EN.Certificate.SharedKeys.v26929, maskMove16), (EN.Certificate.SharedKeys.v26008, maskMove17), (EN.Certificate.SharedKeys.v26577, maskMove18), (EN.Certificate.SharedKeys.v26142, maskMove19), (EN.Certificate.SharedKeys.v26698, maskMove20), (EN.Certificate.SharedKeys.v28146, maskMove21), (EN.Certificate.SharedKeys.v28212, maskMove22), (EN.Certificate.SharedKeys.v28931, maskMove23), (EN.Certificate.SharedKeys.v28977, maskMove24), (EN.Certificate.SharedKeys.v29117, maskMove25), (EN.Certificate.SharedKeys.v29183, maskMove26), (EN.Certificate.SharedKeys.v29249, maskMove27), (EN.Certificate.SharedKeys.v29327, maskMove28), (EN.Certificate.SharedKeys.v29393, maskMove29), (EN.Certificate.SharedKeys.v29471, maskMove30), (EN.Certificate.SharedKeys.v29549, maskMove31), (EN.Certificate.SharedKeys.v29640, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-3487) 262144, #[(⟨6, 695, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6830, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05271, maskMove0), (EN.Certificate.SharedKeys.v18121, maskMove33), (EN.Certificate.SharedKeys.v18301, maskMove34), (EN.Certificate.SharedKeys.v22110, maskMove35), (EN.Certificate.SharedKeys.v22274, maskMove36), (EN.Certificate.SharedKeys.v19055, maskMove37), (EN.Certificate.SharedKeys.v19227, maskMove38), (EN.Certificate.SharedKeys.v22756, maskMove39), (EN.Certificate.SharedKeys.v22845, maskMove40), (EN.Certificate.SharedKeys.v25670, maskMove9), (EN.Certificate.SharedKeys.v25706, maskMove10), (EN.Certificate.SharedKeys.v25876, maskMove11), (EN.Certificate.SharedKeys.v25932, maskMove12), (EN.Certificate.SharedKeys.v26163, maskMove13), (EN.Certificate.SharedKeys.v26229, maskMove14), (EN.Certificate.SharedKeys.v26851, maskMove15), (EN.Certificate.SharedKeys.v26929, maskMove16), (EN.Certificate.SharedKeys.v27512, maskMove41), (EN.Certificate.SharedKeys.v27567, maskMove42), (EN.Certificate.SharedKeys.v28314, maskMove43), (EN.Certificate.SharedKeys.v28380, maskMove44), (EN.Certificate.SharedKeys.v27815, maskMove45), (EN.Certificate.SharedKeys.v27881, maskMove46), (EN.Certificate.SharedKeys.v29005, maskMove47), (EN.Certificate.SharedKeys.v29048, maskMove48), (EN.Certificate.SharedKeys.v29117, maskMove25), (EN.Certificate.SharedKeys.v29183, maskMove26), (EN.Certificate.SharedKeys.v29249, maskMove27), (EN.Certificate.SharedKeys.v29327, maskMove28), (EN.Certificate.SharedKeys.v29393, maskMove29), (EN.Certificate.SharedKeys.v29471, maskMove30), (EN.Certificate.SharedKeys.v29549, maskMove31), (EN.Certificate.SharedKeys.v29640, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-1052323) 67108864, #[(⟨6, 695, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39526, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05270, maskMove0), (EN.Certificate.SharedKeys.v21853, maskMove49), (EN.Certificate.SharedKeys.v24198, maskMove50), (EN.Certificate.SharedKeys.v22266, maskMove51), (EN.Certificate.SharedKeys.v24259, maskMove52), (EN.Certificate.SharedKeys.v24651, maskMove53), (EN.Certificate.SharedKeys.v24805, maskMove54), (EN.Certificate.SharedKeys.v25819, maskMove55), (EN.Certificate.SharedKeys.v26484, maskMove56), (EN.Certificate.SharedKeys.v26008, maskMove17), (EN.Certificate.SharedKeys.v26577, maskMove18), (EN.Certificate.SharedKeys.v26142, maskMove19), (EN.Certificate.SharedKeys.v26698, maskMove20), (EN.Certificate.SharedKeys.v28146, maskMove21), (EN.Certificate.SharedKeys.v28212, maskMove22), (EN.Certificate.SharedKeys.v28931, maskMove23), (EN.Certificate.SharedKeys.v28977, maskMove24), (EN.Certificate.SharedKeys.v27512, maskMove41), (EN.Certificate.SharedKeys.v27567, maskMove42), (EN.Certificate.SharedKeys.v28314, maskMove43), (EN.Certificate.SharedKeys.v28380, maskMove44), (EN.Certificate.SharedKeys.v27815, maskMove45), (EN.Certificate.SharedKeys.v27881, maskMove46), (EN.Certificate.SharedKeys.v29005, maskMove47), (EN.Certificate.SharedKeys.v29048, maskMove48), (EN.Certificate.SharedKeys.v29117, maskMove25), (EN.Certificate.SharedKeys.v29183, maskMove26), (EN.Certificate.SharedKeys.v29249, maskMove27), (EN.Certificate.SharedKeys.v29327, maskMove28), (EN.Certificate.SharedKeys.v29393, maskMove29), (EN.Certificate.SharedKeys.v29471, maskMove30), (EN.Certificate.SharedKeys.v29549, maskMove31), (EN.Certificate.SharedKeys.v29640, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (50583) 67108864, #[(⟨5, 63, 0, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 63, 0, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 127, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 255, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1759, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1791, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 927, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01496, maskMove57), (EN.Certificate.SharedKeys.v04141, maskMove58), (EN.Certificate.SharedKeys.v04385, maskMove59), (EN.Certificate.SharedKeys.v05714, maskMove60), (EN.Certificate.SharedKeys.v06832, maskMove61), (EN.Certificate.SharedKeys.v05716, maskMove62), (EN.Certificate.SharedKeys.v06833, maskMove63), (EN.Certificate.SharedKeys.v08496, maskMove64), (EN.Certificate.SharedKeys.v09378, maskMove65), (EN.Certificate.SharedKeys.v07303, maskMove66), (EN.Certificate.SharedKeys.v07880, maskMove67), (EN.Certificate.SharedKeys.v10071, maskMove68), (EN.Certificate.SharedKeys.v10746, maskMove69), (EN.Certificate.SharedKeys.v10073, maskMove70), (EN.Certificate.SharedKeys.v10748, maskMove71), (EN.Certificate.SharedKeys.v11316, maskMove72), (EN.Certificate.SharedKeys.v11651, maskMove73)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (14403) 16777216, #[(⟨5, 63, 0, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 63, 0, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 695, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1791, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01488, maskMove57), (EN.Certificate.SharedKeys.v05281, maskMove74), (EN.Certificate.SharedKeys.v05716, maskMove62), (EN.Certificate.SharedKeys.v06428, maskMove75), (EN.Certificate.SharedKeys.v06833, maskMove63), (EN.Certificate.SharedKeys.v08402, maskMove76), (EN.Certificate.SharedKeys.v08496, maskMove64), (EN.Certificate.SharedKeys.v09193, maskMove77), (EN.Certificate.SharedKeys.v09378, maskMove65), (EN.Certificate.SharedKeys.v09816, maskMove78), (EN.Certificate.SharedKeys.v10073, maskMove70), (EN.Certificate.SharedKeys.v10428, maskMove79), (EN.Certificate.SharedKeys.v10748, maskMove71), (EN.Certificate.SharedKeys.v11091, maskMove80), (EN.Certificate.SharedKeys.v11316, maskMove72), (EN.Certificate.SharedKeys.v11496, maskMove81), (EN.Certificate.SharedKeys.v11651, maskMove73)]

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
  replayPatternAt 3 ⟨63, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-104957) 8388608, #[(⟨5, 63, 0, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 63, 0, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 247, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 255, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1791, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 957, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01492, maskMove57), (EN.Certificate.SharedKeys.v04269, maskMove82), (EN.Certificate.SharedKeys.v04385, maskMove59), (EN.Certificate.SharedKeys.v06426, maskMove83), (EN.Certificate.SharedKeys.v06832, maskMove61), (EN.Certificate.SharedKeys.v06428, maskMove75), (EN.Certificate.SharedKeys.v06833, maskMove63), (EN.Certificate.SharedKeys.v09193, maskMove77), (EN.Certificate.SharedKeys.v09378, maskMove65), (EN.Certificate.SharedKeys.v07632, maskMove84), (EN.Certificate.SharedKeys.v07880, maskMove67), (EN.Certificate.SharedKeys.v10426, maskMove85), (EN.Certificate.SharedKeys.v10746, maskMove69), (EN.Certificate.SharedKeys.v10428, maskMove79), (EN.Certificate.SharedKeys.v10748, maskMove71), (EN.Certificate.SharedKeys.v11496, maskMove81), (EN.Certificate.SharedKeys.v11651, maskMove73)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-773241) 67108864, #[(⟨5, 63, 0, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 63, 0, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 695, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1791, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01489, maskMove57), (EN.Certificate.SharedKeys.v05279, maskMove86), (EN.Certificate.SharedKeys.v05714, maskMove60), (EN.Certificate.SharedKeys.v06426, maskMove83), (EN.Certificate.SharedKeys.v06832, maskMove61), (EN.Certificate.SharedKeys.v08402, maskMove76), (EN.Certificate.SharedKeys.v08496, maskMove64), (EN.Certificate.SharedKeys.v09193, maskMove77), (EN.Certificate.SharedKeys.v09378, maskMove65), (EN.Certificate.SharedKeys.v09814, maskMove87), (EN.Certificate.SharedKeys.v10071, maskMove68), (EN.Certificate.SharedKeys.v10426, maskMove85), (EN.Certificate.SharedKeys.v10746, maskMove69), (EN.Certificate.SharedKeys.v11091, maskMove80), (EN.Certificate.SharedKeys.v11316, maskMove72), (EN.Certificate.SharedKeys.v11496, maskMove81), (EN.Certificate.SharedKeys.v11651, maskMove73)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-712295) 67108864, #[(⟨5, 63, 0, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 63, 0, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 923, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 927, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01487, maskMove57), (EN.Certificate.SharedKeys.v07104, maskMove88), (EN.Certificate.SharedKeys.v07303, maskMove66), (EN.Certificate.SharedKeys.v07632, maskMove84), (EN.Certificate.SharedKeys.v07880, maskMove67), (EN.Certificate.SharedKeys.v09814, maskMove87), (EN.Certificate.SharedKeys.v10071, maskMove68), (EN.Certificate.SharedKeys.v10426, maskMove85), (EN.Certificate.SharedKeys.v10746, maskMove69), (EN.Certificate.SharedKeys.v09816, maskMove78), (EN.Certificate.SharedKeys.v10073, maskMove70), (EN.Certificate.SharedKeys.v10428, maskMove79), (EN.Certificate.SharedKeys.v10748, maskMove71), (EN.Certificate.SharedKeys.v11091, maskMove80), (EN.Certificate.SharedKeys.v11316, maskMove72), (EN.Certificate.SharedKeys.v11496, maskMove81), (EN.Certificate.SharedKeys.v11651, maskMove73)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (529121) 33554432, #[(⟨6, 695, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05282, maskMove0), (EN.Certificate.SharedKeys.v16313, maskMove89), (EN.Certificate.SharedKeys.v16981, maskMove90), (EN.Certificate.SharedKeys.v17083, maskMove91), (EN.Certificate.SharedKeys.v18570, maskMove92), (EN.Certificate.SharedKeys.v18174, maskMove2), (EN.Certificate.SharedKeys.v18901, maskMove4), (EN.Certificate.SharedKeys.v21999, maskMove6), (EN.Certificate.SharedKeys.v22623, maskMove8), (EN.Certificate.SharedKeys.v18302, maskMove34), (EN.Certificate.SharedKeys.v22275, maskMove36), (EN.Certificate.SharedKeys.v19228, maskMove38), (EN.Certificate.SharedKeys.v22846, maskMove40), (EN.Certificate.SharedKeys.v25707, maskMove93), (EN.Certificate.SharedKeys.v25933, maskMove94), (EN.Certificate.SharedKeys.v26230, maskMove14), (EN.Certificate.SharedKeys.v26930, maskMove16), (EN.Certificate.SharedKeys.v24197, maskMove50), (EN.Certificate.SharedKeys.v24258, maskMove52), (EN.Certificate.SharedKeys.v24804, maskMove54), (EN.Certificate.SharedKeys.v26483, maskMove56), (EN.Certificate.SharedKeys.v26583, maskMove18), (EN.Certificate.SharedKeys.v26704, maskMove20), (EN.Certificate.SharedKeys.v28213, maskMove22), (EN.Certificate.SharedKeys.v28978, maskMove24), (EN.Certificate.SharedKeys.v27568, maskMove42), (EN.Certificate.SharedKeys.v28381, maskMove44), (EN.Certificate.SharedKeys.v27882, maskMove46), (EN.Certificate.SharedKeys.v29049, maskMove48), (EN.Certificate.SharedKeys.v29184, maskMove26), (EN.Certificate.SharedKeys.v29328, maskMove28), (EN.Certificate.SharedKeys.v29472, maskMove30), (EN.Certificate.SharedKeys.v29641, maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-693747) 67108864, #[(⟨6, 695, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05281, maskMove0), (EN.Certificate.SharedKeys.v16458, maskMove95), (EN.Certificate.SharedKeys.v16981, maskMove90), (EN.Certificate.SharedKeys.v18413, maskMove96), (EN.Certificate.SharedKeys.v18570, maskMove92), (EN.Certificate.SharedKeys.v18503, maskMove3), (EN.Certificate.SharedKeys.v18901, maskMove4), (EN.Certificate.SharedKeys.v22555, maskMove7), (EN.Certificate.SharedKeys.v22623, maskMove8), (EN.Certificate.SharedKeys.v22111, maskMove35), (EN.Certificate.SharedKeys.v22275, maskMove36), (EN.Certificate.SharedKeys.v22757, maskMove39), (EN.Certificate.SharedKeys.v22846, maskMove40), (EN.Certificate.SharedKeys.v25885, maskMove11), (EN.Certificate.SharedKeys.v25933, maskMove94), (EN.Certificate.SharedKeys.v26852, maskMove15), (EN.Certificate.SharedKeys.v26930, maskMove16), (EN.Certificate.SharedKeys.v22258, maskMove51), (EN.Certificate.SharedKeys.v24258, maskMove52), (EN.Certificate.SharedKeys.v25818, maskMove55), (EN.Certificate.SharedKeys.v26483, maskMove56), (EN.Certificate.SharedKeys.v26147, maskMove19), (EN.Certificate.SharedKeys.v26704, maskMove20), (EN.Certificate.SharedKeys.v28932, maskMove23), (EN.Certificate.SharedKeys.v28978, maskMove24), (EN.Certificate.SharedKeys.v28315, maskMove43), (EN.Certificate.SharedKeys.v28381, maskMove44), (EN.Certificate.SharedKeys.v29006, maskMove47), (EN.Certificate.SharedKeys.v29049, maskMove48), (EN.Certificate.SharedKeys.v29250, maskMove27), (EN.Certificate.SharedKeys.v29328, maskMove28), (EN.Certificate.SharedKeys.v29550, maskMove31), (EN.Certificate.SharedKeys.v29641, maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (67425) 8388608, #[(⟨6, 695, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2923, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05280, maskMove0), (EN.Certificate.SharedKeys.v16878, maskMove97), (EN.Certificate.SharedKeys.v17083, maskMove91), (EN.Certificate.SharedKeys.v18413, maskMove96), (EN.Certificate.SharedKeys.v18570, maskMove92), (EN.Certificate.SharedKeys.v21869, maskMove5), (EN.Certificate.SharedKeys.v21999, maskMove6), (EN.Certificate.SharedKeys.v22555, maskMove7), (EN.Certificate.SharedKeys.v22623, maskMove8), (EN.Certificate.SharedKeys.v19056, maskMove37), (EN.Certificate.SharedKeys.v19228, maskMove38), (EN.Certificate.SharedKeys.v22757, maskMove39), (EN.Certificate.SharedKeys.v22846, maskMove40), (EN.Certificate.SharedKeys.v26164, maskMove13), (EN.Certificate.SharedKeys.v26230, maskMove14), (EN.Certificate.SharedKeys.v26852, maskMove15), (EN.Certificate.SharedKeys.v26930, maskMove16), (EN.Certificate.SharedKeys.v24650, maskMove53), (EN.Certificate.SharedKeys.v24804, maskMove54), (EN.Certificate.SharedKeys.v25818, maskMove55), (EN.Certificate.SharedKeys.v26483, maskMove56), (EN.Certificate.SharedKeys.v28147, maskMove21), (EN.Certificate.SharedKeys.v28213, maskMove22), (EN.Certificate.SharedKeys.v28932, maskMove23), (EN.Certificate.SharedKeys.v28978, maskMove24), (EN.Certificate.SharedKeys.v27816, maskMove45), (EN.Certificate.SharedKeys.v27882, maskMove46), (EN.Certificate.SharedKeys.v29006, maskMove47), (EN.Certificate.SharedKeys.v29049, maskMove48), (EN.Certificate.SharedKeys.v29394, maskMove29), (EN.Certificate.SharedKeys.v29472, maskMove30), (EN.Certificate.SharedKeys.v29550, maskMove31), (EN.Certificate.SharedKeys.v29641, maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-122557) 8388608, #[(⟨6, 695, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6823, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05279, maskMove0), (EN.Certificate.SharedKeys.v17951, maskMove98), (EN.Certificate.SharedKeys.v18174, maskMove2), (EN.Certificate.SharedKeys.v18503, maskMove3), (EN.Certificate.SharedKeys.v18901, maskMove4), (EN.Certificate.SharedKeys.v21869, maskMove5), (EN.Certificate.SharedKeys.v21999, maskMove6), (EN.Certificate.SharedKeys.v22555, maskMove7), (EN.Certificate.SharedKeys.v22623, maskMove8), (EN.Certificate.SharedKeys.v25678, maskMove99), (EN.Certificate.SharedKeys.v25707, maskMove93), (EN.Certificate.SharedKeys.v25885, maskMove11), (EN.Certificate.SharedKeys.v25933, maskMove94), (EN.Certificate.SharedKeys.v26164, maskMove13), (EN.Certificate.SharedKeys.v26230, maskMove14), (EN.Certificate.SharedKeys.v26852, maskMove15), (EN.Certificate.SharedKeys.v26930, maskMove16), (EN.Certificate.SharedKeys.v26013, maskMove17), (EN.Certificate.SharedKeys.v26583, maskMove18), (EN.Certificate.SharedKeys.v26147, maskMove19), (EN.Certificate.SharedKeys.v26704, maskMove20), (EN.Certificate.SharedKeys.v28147, maskMove21), (EN.Certificate.SharedKeys.v28213, maskMove22), (EN.Certificate.SharedKeys.v28932, maskMove23), (EN.Certificate.SharedKeys.v28978, maskMove24), (EN.Certificate.SharedKeys.v29118, maskMove25), (EN.Certificate.SharedKeys.v29184, maskMove26), (EN.Certificate.SharedKeys.v29250, maskMove27), (EN.Certificate.SharedKeys.v29328, maskMove28), (EN.Certificate.SharedKeys.v29394, maskMove29), (EN.Certificate.SharedKeys.v29472, maskMove30), (EN.Certificate.SharedKeys.v29550, maskMove31), (EN.Certificate.SharedKeys.v29641, maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-80239) 8388608, #[(⟨6, 695, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6830, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05278, maskMove0), (EN.Certificate.SharedKeys.v18122, maskMove33), (EN.Certificate.SharedKeys.v18302, maskMove34), (EN.Certificate.SharedKeys.v22111, maskMove35), (EN.Certificate.SharedKeys.v22275, maskMove36), (EN.Certificate.SharedKeys.v19056, maskMove37), (EN.Certificate.SharedKeys.v19228, maskMove38), (EN.Certificate.SharedKeys.v22757, maskMove39), (EN.Certificate.SharedKeys.v22846, maskMove40), (EN.Certificate.SharedKeys.v25678, maskMove99), (EN.Certificate.SharedKeys.v25707, maskMove93), (EN.Certificate.SharedKeys.v25885, maskMove11), (EN.Certificate.SharedKeys.v25933, maskMove94), (EN.Certificate.SharedKeys.v26164, maskMove13), (EN.Certificate.SharedKeys.v26230, maskMove14), (EN.Certificate.SharedKeys.v26852, maskMove15), (EN.Certificate.SharedKeys.v26930, maskMove16), (EN.Certificate.SharedKeys.v27513, maskMove41), (EN.Certificate.SharedKeys.v27568, maskMove42), (EN.Certificate.SharedKeys.v28315, maskMove43), (EN.Certificate.SharedKeys.v28381, maskMove44), (EN.Certificate.SharedKeys.v27816, maskMove45), (EN.Certificate.SharedKeys.v27882, maskMove46), (EN.Certificate.SharedKeys.v29006, maskMove47), (EN.Certificate.SharedKeys.v29049, maskMove48), (EN.Certificate.SharedKeys.v29118, maskMove25), (EN.Certificate.SharedKeys.v29184, maskMove26), (EN.Certificate.SharedKeys.v29250, maskMove27), (EN.Certificate.SharedKeys.v29328, maskMove28), (EN.Certificate.SharedKeys.v29394, maskMove29), (EN.Certificate.SharedKeys.v29472, maskMove30), (EN.Certificate.SharedKeys.v29550, maskMove31), (EN.Certificate.SharedKeys.v29641, maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-179015) 67108864, #[(⟨6, 695, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39526, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05277, maskMove0), (EN.Certificate.SharedKeys.v21845, maskMove49), (EN.Certificate.SharedKeys.v24197, maskMove50), (EN.Certificate.SharedKeys.v22258, maskMove51), (EN.Certificate.SharedKeys.v24258, maskMove52), (EN.Certificate.SharedKeys.v24650, maskMove53), (EN.Certificate.SharedKeys.v24804, maskMove54), (EN.Certificate.SharedKeys.v25818, maskMove55), (EN.Certificate.SharedKeys.v26483, maskMove56), (EN.Certificate.SharedKeys.v26013, maskMove17), (EN.Certificate.SharedKeys.v26583, maskMove18), (EN.Certificate.SharedKeys.v26147, maskMove19), (EN.Certificate.SharedKeys.v26704, maskMove20), (EN.Certificate.SharedKeys.v28147, maskMove21), (EN.Certificate.SharedKeys.v28213, maskMove22), (EN.Certificate.SharedKeys.v28932, maskMove23), (EN.Certificate.SharedKeys.v28978, maskMove24), (EN.Certificate.SharedKeys.v27513, maskMove41), (EN.Certificate.SharedKeys.v27568, maskMove42), (EN.Certificate.SharedKeys.v28315, maskMove43), (EN.Certificate.SharedKeys.v28381, maskMove44), (EN.Certificate.SharedKeys.v27816, maskMove45), (EN.Certificate.SharedKeys.v27882, maskMove46), (EN.Certificate.SharedKeys.v29006, maskMove47), (EN.Certificate.SharedKeys.v29049, maskMove48), (EN.Certificate.SharedKeys.v29118, maskMove25), (EN.Certificate.SharedKeys.v29184, maskMove26), (EN.Certificate.SharedKeys.v29250, maskMove27), (EN.Certificate.SharedKeys.v29328, maskMove28), (EN.Certificate.SharedKeys.v29394, maskMove29), (EN.Certificate.SharedKeys.v29472, maskMove30), (EN.Certificate.SharedKeys.v29550, maskMove31), (EN.Certificate.SharedKeys.v29641, maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 1), (0, 2), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-143321) 33554432, #[(⟨4, 31, 0, 1, #[0, 1, 1, 0]⟩, 1), (⟨4, 31, 0, 1, #[0, 2, 1, 0]⟩, -1), (⟨5, 63, 0, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 127, 0, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 0, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 0, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 511, 0, 2, #[0, 1, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00558, maskMove100), (EN.Certificate.SharedKeys.v01517, maskMove101), (EN.Certificate.SharedKeys.v01768, maskMove102), (EN.Certificate.SharedKeys.v02879, maskMove103), (EN.Certificate.SharedKeys.v03299, maskMove104), (EN.Certificate.SharedKeys.v02898, maskMove105), (EN.Certificate.SharedKeys.v03315, maskMove106), (EN.Certificate.SharedKeys.v03578, maskMove107), (EN.Certificate.SharedKeys.v03677, maskMove108)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 1), (0, 2), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-732593) 67108864, #[(⟨4, 31, 0, 1, #[0, 1, 1, 0]⟩, 1), (⟨4, 31, 0, 1, #[0, 1, 2, 0]⟩, -1), (⟨5, 187, 0, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 1, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00555, maskMove100), (EN.Certificate.SharedKeys.v02104, maskMove109), (EN.Certificate.SharedKeys.v02814, maskMove110), (EN.Certificate.SharedKeys.v02879, maskMove103), (EN.Certificate.SharedKeys.v03299, maskMove104), (EN.Certificate.SharedKeys.v03214, maskMove111), (EN.Certificate.SharedKeys.v03556, maskMove112), (EN.Certificate.SharedKeys.v03578, maskMove107), (EN.Certificate.SharedKeys.v03677, maskMove108)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05392
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05408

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
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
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
  source := 319
  destination := 223
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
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
  source := 575
  destination := 223
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 3
  source := 639
  destination := 255
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 3
  source := 831
  destination := 495
  witness := ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩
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
  source := 567
  destination := 187
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 3
  source := 631
  destination := 223
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 3
  source := 823
  destination := 254
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 3
  source := 887
  destination := 495
  witness := ⟨#[1, 0, 3, 4, 2], #[1, 0, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 3
  source := 187
  destination := 187
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 2667
  destination := 695
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 4
  source := 2683
  destination := 763
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 2923
  destination := 955
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 4
  source := 2939
  destination := 1783
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 10859
  destination := 1781
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 10875
  destination := 1789
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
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
  source := 11131
  destination := 5879
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 19051
  destination := 1885
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 19067
  destination := 5943
  witness := ⟨#[2, 1, 0, 5, 4, 3], #[2, 1, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 19307
  destination := 2013
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 19323
  destination := 6007
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 27243
  destination := 6010
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 27259
  destination := 6011
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 27499
  destination := 6014
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 27515
  destination := 6015
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 635
  destination := 635
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 4
  source := 891
  destination := 763
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 4
  source := 8827
  destination := 766
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 4
  source := 9083
  destination := 1789
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 4
  source := 17019
  destination := 5911
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 4
  source := 17275
  destination := 5943
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 4
  source := 25211
  destination := 5949
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 4
  source := 25467
  destination := 6011
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 4
  source := 875
  destination := 695
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 4
  source := 9067
  destination := 1781
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 4
  source := 17259
  destination := 1885
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 4
  source := 25451
  destination := 6010
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 4
  source := 8811
  destination := 758
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 4
  source := 25195
  destination := 5948
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 4
  source := 17003
  destination := 1780
  witness := ⟨#[3, 1, 2, 4, 0, 5], #[4, 1, 2, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 4
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 4
  source := 383
  destination := 255
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 4
  source := 2175
  destination := 703
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 4
  source := 2431
  destination := 767
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 4
  source := 8319
  destination := 703
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 4
  source := 8575
  destination := 767
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 4
  source := 10367
  destination := 1759
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 4
  source := 10623
  destination := 1791
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 4
  source := 16511
  destination := 927
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 4
  source := 16767
  destination := 959
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 18559
  destination := 1887
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 4
  source := 18815
  destination := 1919
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 4
  source := 24703
  destination := 1887
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 24959
  destination := 1919
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 26751
  destination := 2015
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 27007
  destination := 2047
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 2159
  destination := 695
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 2415
  destination := 763
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 10351
  destination := 1751
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 10607
  destination := 1789
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 18543
  destination := 1885
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 18799
  destination := 1917
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 26735
  destination := 2014
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 26991
  destination := 2046
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 367
  destination := 247
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 8559
  destination := 763
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 16751
  destination := 957
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 24943
  destination := 1917
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 8303
  destination := 695
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 24687
  destination := 1885
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 16495
  destination := 923
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 695
  destination := 695
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 2423
  destination := 2423
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 3447
  destination := 2927
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 18807
  destination := 2939
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 19831
  destination := 6895
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 133495
  destination := 6831
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 134519
  destination := 7087
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 149879
  destination := 39535
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 150903
  destination := 39663
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 526711
  destination := 6845
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 527735
  destination := 39543
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 543095
  destination := 7101
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 544119
  destination := 39671
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 657783
  destination := 43823
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 658807
  destination := 43887
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 674167
  destination := 43895
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 675191
  destination := 44015
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 1050999
  destination := 41955
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 1052023
  destination := 41959
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 1067383
  destination := 42223
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 1068407
  destination := 44007
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 1182071
  destination := 44009
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 1183095
  destination := 44011
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 1198455
  destination := 44463
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 1199479
  destination := 44527
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 5
  source := 1575287
  destination := 44343
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 5
  source := 1576311
  destination := 44471
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 5
  source := 1591671
  destination := 44407
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 5
  source := 1592695
  destination := 44535
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 5
  source := 1706359
  destination := 44537
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 5
  source := 1707383
  destination := 44539
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 5
  source := 1722743
  destination := 44541
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 5
  source := 1723767
  destination := 44543
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 5
  source := 3415
  destination := 2547
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 5
  source := 19799
  destination := 6891
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 5
  source := 134487
  destination := 6893
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 5
  source := 150871
  destination := 39659
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 5
  source := 527703
  destination := 39539
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 5
  source := 544087
  destination := 39667
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove115 : CheckedMaskMove where
  level := 5
  source := 658775
  destination := 43885
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove116 : CheckedMaskMove where
  level := 5
  source := 675159
  destination := 44014
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove117 : CheckedMaskMove where
  level := 5
  source := 1051991
  destination := 39542
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove118 : CheckedMaskMove where
  level := 5
  source := 1068375
  destination := 43879
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove119 : CheckedMaskMove where
  level := 5
  source := 1183063
  destination := 43893
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove120 : CheckedMaskMove where
  level := 5
  source := 1199447
  destination := 44526
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove121 : CheckedMaskMove where
  level := 5
  source := 1576279
  destination := 44470
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove122 : CheckedMaskMove where
  level := 5
  source := 1592663
  destination := 44534
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove123 : CheckedMaskMove where
  level := 5
  source := 1707351
  destination := 44538
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove124 : CheckedMaskMove where
  level := 5
  source := 1723735
  destination := 44542
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove125 : CheckedMaskMove where
  level := 5
  source := 18775
  destination := 2923
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove126 : CheckedMaskMove where
  level := 5
  source := 149847
  destination := 39527
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove127 : CheckedMaskMove where
  level := 5
  source := 543063
  destination := 7093
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove128 : CheckedMaskMove where
  level := 5
  source := 674135
  destination := 43894
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove129 : CheckedMaskMove where
  level := 5
  source := 1067351
  destination := 42219
  witness := ⟨#[1, 2, 0, 6, 5, 3, 4], #[2, 0, 1, 5, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove130 : CheckedMaskMove where
  level := 5
  source := 1198423
  destination := 44462
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove131 : CheckedMaskMove where
  level := 5
  source := 1591639
  destination := 44406
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove132 : CheckedMaskMove where
  level := 5
  source := 1722711
  destination := 44540
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove133 : CheckedMaskMove where
  level := 5
  source := 133463
  destination := 6823
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove134 : CheckedMaskMove where
  level := 5
  source := 657751
  destination := 43821
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove135 : CheckedMaskMove where
  level := 5
  source := 1182039
  destination := 43889
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove136 : CheckedMaskMove where
  level := 5
  source := 1706327
  destination := 44536
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 1), (0, 2), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-299299) 16777216, #[(⟨4, 31, 0, 1, #[0, 1, 1, 0]⟩, 1), (⟨4, 31, 0, 1, #[1, 1, 1, 0]⟩, -1), (⟨5, 63, 0, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 127, 0, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 255, 0, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 495, 0, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 1, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00568, maskMove0), (EN.Certificate.SharedKeys.v01475, maskMove1), (EN.Certificate.SharedKeys.v01768, maskMove2), (EN.Certificate.SharedKeys.v02814, maskMove3), (EN.Certificate.SharedKeys.v03299, maskMove4), (EN.Certificate.SharedKeys.v02851, maskMove5), (EN.Certificate.SharedKeys.v03315, maskMove6), (EN.Certificate.SharedKeys.v03556, maskMove7), (EN.Certificate.SharedKeys.v03677, maskMove8)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 1), (0, 2), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-8665685) 67108864, #[(⟨4, 31, 0, 1, #[0, 1, 1, 0]⟩, 1), (⟨4, 31, 0, 1, #[0, 1, 1, 1]⟩, -1), (⟨5, 187, 4, 5, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 223, 0, 6, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 255, 0, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 495, 0, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 1, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00554, maskMove0), (EN.Certificate.SharedKeys.v02226, maskMove9), (EN.Certificate.SharedKeys.v02851, maskMove5), (EN.Certificate.SharedKeys.v02898, maskMove10), (EN.Certificate.SharedKeys.v03315, maskMove6), (EN.Certificate.SharedKeys.v03214, maskMove11), (EN.Certificate.SharedKeys.v03556, maskMove7), (EN.Certificate.SharedKeys.v03578, maskMove12), (EN.Certificate.SharedKeys.v03677, maskMove8)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-295307) 67108864, #[(⟨5, 187, 0, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 187, 0, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 695, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02095, maskMove13), (EN.Certificate.SharedKeys.v05289, maskMove14), (EN.Certificate.SharedKeys.v06485, maskMove15), (EN.Certificate.SharedKeys.v07483, maskMove16), (EN.Certificate.SharedKeys.v08939, maskMove17), (EN.Certificate.SharedKeys.v08738, maskMove18), (EN.Certificate.SharedKeys.v09249, maskMove19), (EN.Certificate.SharedKeys.v12039, maskMove20), (EN.Certificate.SharedKeys.v12159, maskMove21), (EN.Certificate.SharedKeys.v09833, maskMove22), (EN.Certificate.SharedKeys.v12620, maskMove23), (EN.Certificate.SharedKeys.v10981, maskMove24), (EN.Certificate.SharedKeys.v13399, maskMove25), (EN.Certificate.SharedKeys.v13556, maskMove26), (EN.Certificate.SharedKeys.v13759, maskMove27), (EN.Certificate.SharedKeys.v13988, maskMove28), (EN.Certificate.SharedKeys.v14264, maskMove29)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-160029) 8388608, #[(⟨5, 187, 0, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 187, 0, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 635, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02104, maskMove13), (EN.Certificate.SharedKeys.v04581, maskMove30), (EN.Certificate.SharedKeys.v06435, maskMove31), (EN.Certificate.SharedKeys.v06485, maskMove15), (EN.Certificate.SharedKeys.v08939, maskMove17), (EN.Certificate.SharedKeys.v06706, maskMove32), (EN.Certificate.SharedKeys.v09206, maskMove33), (EN.Certificate.SharedKeys.v09249, maskMove19), (EN.Certificate.SharedKeys.v12159, maskMove21), (EN.Certificate.SharedKeys.v12392, maskMove34), (EN.Certificate.SharedKeys.v12598, maskMove35), (EN.Certificate.SharedKeys.v12620, maskMove23), (EN.Certificate.SharedKeys.v13399, maskMove25), (EN.Certificate.SharedKeys.v12924, maskMove36), (EN.Certificate.SharedKeys.v13710, maskMove37), (EN.Certificate.SharedKeys.v13759, maskMove27), (EN.Certificate.SharedKeys.v14264, maskMove29)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (87813) 67108864, #[(⟨5, 187, 0, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 187, 0, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 695, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02099, maskMove13), (EN.Certificate.SharedKeys.v05224, maskMove38), (EN.Certificate.SharedKeys.v06435, maskMove31), (EN.Certificate.SharedKeys.v07483, maskMove16), (EN.Certificate.SharedKeys.v08939, maskMove17), (EN.Certificate.SharedKeys.v08687, maskMove39), (EN.Certificate.SharedKeys.v09206, maskMove33), (EN.Certificate.SharedKeys.v12039, maskMove20), (EN.Certificate.SharedKeys.v12159, maskMove21), (EN.Certificate.SharedKeys.v09811, maskMove40), (EN.Certificate.SharedKeys.v12598, maskMove35), (EN.Certificate.SharedKeys.v10981, maskMove24), (EN.Certificate.SharedKeys.v13399, maskMove25), (EN.Certificate.SharedKeys.v13507, maskMove41), (EN.Certificate.SharedKeys.v13710, maskMove37), (EN.Certificate.SharedKeys.v13988, maskMove28), (EN.Certificate.SharedKeys.v14264, maskMove29)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-133891) 33554432, #[(⟨5, 187, 0, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 187, 0, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 758, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02094, maskMove13), (EN.Certificate.SharedKeys.v05860, maskMove42), (EN.Certificate.SharedKeys.v06706, maskMove32), (EN.Certificate.SharedKeys.v08687, maskMove39), (EN.Certificate.SharedKeys.v09206, maskMove33), (EN.Certificate.SharedKeys.v08738, maskMove18), (EN.Certificate.SharedKeys.v09249, maskMove19), (EN.Certificate.SharedKeys.v12039, maskMove20), (EN.Certificate.SharedKeys.v12159, maskMove21), (EN.Certificate.SharedKeys.v12791, maskMove43), (EN.Certificate.SharedKeys.v12924, maskMove36), (EN.Certificate.SharedKeys.v13507, maskMove41), (EN.Certificate.SharedKeys.v13710, maskMove37), (EN.Certificate.SharedKeys.v13556, maskMove26), (EN.Certificate.SharedKeys.v13759, maskMove27), (EN.Certificate.SharedKeys.v13988, maskMove28), (EN.Certificate.SharedKeys.v14264, maskMove29)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-21385) 8388608, #[(⟨5, 187, 0, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 187, 0, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1780, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02093, maskMove13), (EN.Certificate.SharedKeys.v08606, maskMove44), (EN.Certificate.SharedKeys.v12392, maskMove34), (EN.Certificate.SharedKeys.v09811, maskMove40), (EN.Certificate.SharedKeys.v12598, maskMove35), (EN.Certificate.SharedKeys.v09833, maskMove22), (EN.Certificate.SharedKeys.v12620, maskMove23), (EN.Certificate.SharedKeys.v10981, maskMove24), (EN.Certificate.SharedKeys.v13399, maskMove25), (EN.Certificate.SharedKeys.v12791, maskMove43), (EN.Certificate.SharedKeys.v12924, maskMove36), (EN.Certificate.SharedKeys.v13507, maskMove41), (EN.Certificate.SharedKeys.v13710, maskMove37), (EN.Certificate.SharedKeys.v13556, maskMove26), (EN.Certificate.SharedKeys.v13759, maskMove27), (EN.Certificate.SharedKeys.v13988, maskMove28), (EN.Certificate.SharedKeys.v14264, maskMove29)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-683977) 33554432, #[(⟨5, 63, 0, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 63, 0, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 127, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 255, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1759, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1791, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 927, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01517, maskMove1), (EN.Certificate.SharedKeys.v04147, maskMove45), (EN.Certificate.SharedKeys.v04391, maskMove46), (EN.Certificate.SharedKeys.v05723, maskMove47), (EN.Certificate.SharedKeys.v06840, maskMove48), (EN.Certificate.SharedKeys.v05728, maskMove49), (EN.Certificate.SharedKeys.v06845, maskMove50), (EN.Certificate.SharedKeys.v08503, maskMove51), (EN.Certificate.SharedKeys.v09391, maskMove52), (EN.Certificate.SharedKeys.v07316, maskMove53), (EN.Certificate.SharedKeys.v07900, maskMove54), (EN.Certificate.SharedKeys.v10087, maskMove55), (EN.Certificate.SharedKeys.v10769, maskMove56), (EN.Certificate.SharedKeys.v10092, maskMove57), (EN.Certificate.SharedKeys.v10774, maskMove58), (EN.Certificate.SharedKeys.v11336, maskMove59), (EN.Certificate.SharedKeys.v11676, maskMove60)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-901467) 67108864, #[(⟨5, 63, 0, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 63, 0, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 695, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2046, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01508, maskMove1), (EN.Certificate.SharedKeys.v05288, maskMove61), (EN.Certificate.SharedKeys.v05723, maskMove47), (EN.Certificate.SharedKeys.v06435, maskMove62), (EN.Certificate.SharedKeys.v06840, maskMove48), (EN.Certificate.SharedKeys.v08409, maskMove63), (EN.Certificate.SharedKeys.v08503, maskMove51), (EN.Certificate.SharedKeys.v09206, maskMove64), (EN.Certificate.SharedKeys.v09391, maskMove52), (EN.Certificate.SharedKeys.v09830, maskMove65), (EN.Certificate.SharedKeys.v10087, maskMove55), (EN.Certificate.SharedKeys.v10449, maskMove66), (EN.Certificate.SharedKeys.v10769, maskMove56), (EN.Certificate.SharedKeys.v11111, maskMove67), (EN.Certificate.SharedKeys.v11336, maskMove59), (EN.Certificate.SharedKeys.v11521, maskMove68), (EN.Certificate.SharedKeys.v11676, maskMove60)]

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
  replayPatternAt 3 ⟨63, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (56941) 4194304, #[(⟨5, 63, 0, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 63, 0, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 247, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 255, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 959, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01512, maskMove1), (EN.Certificate.SharedKeys.v04263, maskMove69), (EN.Certificate.SharedKeys.v04391, maskMove46), (EN.Certificate.SharedKeys.v06435, maskMove62), (EN.Certificate.SharedKeys.v06840, maskMove48), (EN.Certificate.SharedKeys.v06447, maskMove70), (EN.Certificate.SharedKeys.v06845, maskMove50), (EN.Certificate.SharedKeys.v09206, maskMove64), (EN.Certificate.SharedKeys.v09391, maskMove52), (EN.Certificate.SharedKeys.v07639, maskMove71), (EN.Certificate.SharedKeys.v07900, maskMove54), (EN.Certificate.SharedKeys.v10449, maskMove66), (EN.Certificate.SharedKeys.v10769, maskMove56), (EN.Certificate.SharedKeys.v10454, maskMove72), (EN.Certificate.SharedKeys.v10774, maskMove58), (EN.Certificate.SharedKeys.v11521, maskMove68), (EN.Certificate.SharedKeys.v11676, maskMove60)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (141223) 8388608, #[(⟨5, 63, 0, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 63, 0, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 695, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01507, maskMove1), (EN.Certificate.SharedKeys.v05300, maskMove73), (EN.Certificate.SharedKeys.v05728, maskMove49), (EN.Certificate.SharedKeys.v06447, maskMove70), (EN.Certificate.SharedKeys.v06845, maskMove50), (EN.Certificate.SharedKeys.v08409, maskMove63), (EN.Certificate.SharedKeys.v08503, maskMove51), (EN.Certificate.SharedKeys.v09206, maskMove64), (EN.Certificate.SharedKeys.v09391, maskMove52), (EN.Certificate.SharedKeys.v09835, maskMove74), (EN.Certificate.SharedKeys.v10092, maskMove57), (EN.Certificate.SharedKeys.v10454, maskMove72), (EN.Certificate.SharedKeys.v10774, maskMove58), (EN.Certificate.SharedKeys.v11111, maskMove67), (EN.Certificate.SharedKeys.v11336, maskMove59), (EN.Certificate.SharedKeys.v11521, maskMove68), (EN.Certificate.SharedKeys.v11676, maskMove60)]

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
  replayPatternAt 3 ⟨63, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-155249) 67108864, #[(⟨5, 63, 0, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 63, 0, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 923, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 927, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 959, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01506, maskMove1), (EN.Certificate.SharedKeys.v07118, maskMove75), (EN.Certificate.SharedKeys.v07316, maskMove53), (EN.Certificate.SharedKeys.v07639, maskMove71), (EN.Certificate.SharedKeys.v07900, maskMove54), (EN.Certificate.SharedKeys.v09830, maskMove65), (EN.Certificate.SharedKeys.v10087, maskMove55), (EN.Certificate.SharedKeys.v10449, maskMove66), (EN.Certificate.SharedKeys.v10769, maskMove56), (EN.Certificate.SharedKeys.v09835, maskMove74), (EN.Certificate.SharedKeys.v10092, maskMove57), (EN.Certificate.SharedKeys.v10454, maskMove72), (EN.Certificate.SharedKeys.v10774, maskMove58), (EN.Certificate.SharedKeys.v11111, maskMove67), (EN.Certificate.SharedKeys.v11336, maskMove59), (EN.Certificate.SharedKeys.v11521, maskMove68), (EN.Certificate.SharedKeys.v11676, maskMove60)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (7551) 8388608, #[(⟨6, 695, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05289, maskMove76), (EN.Certificate.SharedKeys.v16314, maskMove77), (EN.Certificate.SharedKeys.v16982, maskMove78), (EN.Certificate.SharedKeys.v17084, maskMove79), (EN.Certificate.SharedKeys.v18571, maskMove80), (EN.Certificate.SharedKeys.v18175, maskMove81), (EN.Certificate.SharedKeys.v18902, maskMove82), (EN.Certificate.SharedKeys.v22000, maskMove83), (EN.Certificate.SharedKeys.v22624, maskMove84), (EN.Certificate.SharedKeys.v18303, maskMove85), (EN.Certificate.SharedKeys.v22276, maskMove86), (EN.Certificate.SharedKeys.v19229, maskMove87), (EN.Certificate.SharedKeys.v22847, maskMove88), (EN.Certificate.SharedKeys.v25710, maskMove89), (EN.Certificate.SharedKeys.v25937, maskMove90), (EN.Certificate.SharedKeys.v26234, maskMove91), (EN.Certificate.SharedKeys.v26935, maskMove92), (EN.Certificate.SharedKeys.v24185, maskMove93), (EN.Certificate.SharedKeys.v24246, maskMove94), (EN.Certificate.SharedKeys.v24806, maskMove95), (EN.Certificate.SharedKeys.v26469, maskMove96), (EN.Certificate.SharedKeys.v26556, maskMove97), (EN.Certificate.SharedKeys.v26677, maskMove98), (EN.Certificate.SharedKeys.v28217, maskMove99), (EN.Certificate.SharedKeys.v28982, maskMove100), (EN.Certificate.SharedKeys.v27571, maskMove101), (EN.Certificate.SharedKeys.v28385, maskMove102), (EN.Certificate.SharedKeys.v27886, maskMove103), (EN.Certificate.SharedKeys.v29054, maskMove104), (EN.Certificate.SharedKeys.v29185, maskMove105), (EN.Certificate.SharedKeys.v29329, maskMove106), (EN.Certificate.SharedKeys.v29473, maskMove107), (EN.Certificate.SharedKeys.v29642, maskMove108)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-146451) 33554432, #[(⟨6, 695, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05288, maskMove76), (EN.Certificate.SharedKeys.v16446, maskMove109), (EN.Certificate.SharedKeys.v16982, maskMove78), (EN.Certificate.SharedKeys.v18414, maskMove110), (EN.Certificate.SharedKeys.v18571, maskMove80), (EN.Certificate.SharedKeys.v18480, maskMove111), (EN.Certificate.SharedKeys.v18902, maskMove82), (EN.Certificate.SharedKeys.v22556, maskMove112), (EN.Certificate.SharedKeys.v22624, maskMove84), (EN.Certificate.SharedKeys.v22112, maskMove113), (EN.Certificate.SharedKeys.v22276, maskMove86), (EN.Certificate.SharedKeys.v22758, maskMove114), (EN.Certificate.SharedKeys.v22847, maskMove88), (EN.Certificate.SharedKeys.v25887, maskMove115), (EN.Certificate.SharedKeys.v25937, maskMove90), (EN.Certificate.SharedKeys.v26857, maskMove116), (EN.Certificate.SharedKeys.v26935, maskMove92), (EN.Certificate.SharedKeys.v22240, maskMove117), (EN.Certificate.SharedKeys.v24246, maskMove94), (EN.Certificate.SharedKeys.v25796, maskMove118), (EN.Certificate.SharedKeys.v26469, maskMove96), (EN.Certificate.SharedKeys.v26129, maskMove119), (EN.Certificate.SharedKeys.v26677, maskMove98), (EN.Certificate.SharedKeys.v28936, maskMove120), (EN.Certificate.SharedKeys.v28982, maskMove100), (EN.Certificate.SharedKeys.v28319, maskMove121), (EN.Certificate.SharedKeys.v28385, maskMove102), (EN.Certificate.SharedKeys.v29011, maskMove122), (EN.Certificate.SharedKeys.v29054, maskMove104), (EN.Certificate.SharedKeys.v29251, maskMove123), (EN.Certificate.SharedKeys.v29329, maskMove106), (EN.Certificate.SharedKeys.v29551, maskMove124), (EN.Certificate.SharedKeys.v29642, maskMove108)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-100811) 33554432, #[(⟨6, 695, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2923, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05287, maskMove76), (EN.Certificate.SharedKeys.v16876, maskMove125), (EN.Certificate.SharedKeys.v17084, maskMove79), (EN.Certificate.SharedKeys.v18414, maskMove110), (EN.Certificate.SharedKeys.v18571, maskMove80), (EN.Certificate.SharedKeys.v21870, maskMove126), (EN.Certificate.SharedKeys.v22000, maskMove83), (EN.Certificate.SharedKeys.v22556, maskMove112), (EN.Certificate.SharedKeys.v22624, maskMove84), (EN.Certificate.SharedKeys.v19057, maskMove127), (EN.Certificate.SharedKeys.v19229, maskMove87), (EN.Certificate.SharedKeys.v22758, maskMove114), (EN.Certificate.SharedKeys.v22847, maskMove88), (EN.Certificate.SharedKeys.v26168, maskMove128), (EN.Certificate.SharedKeys.v26234, maskMove91), (EN.Certificate.SharedKeys.v26857, maskMove116), (EN.Certificate.SharedKeys.v26935, maskMove92), (EN.Certificate.SharedKeys.v24649, maskMove129), (EN.Certificate.SharedKeys.v24806, maskMove95), (EN.Certificate.SharedKeys.v25796, maskMove118), (EN.Certificate.SharedKeys.v26469, maskMove96), (EN.Certificate.SharedKeys.v28151, maskMove130), (EN.Certificate.SharedKeys.v28217, maskMove99), (EN.Certificate.SharedKeys.v28936, maskMove120), (EN.Certificate.SharedKeys.v28982, maskMove100), (EN.Certificate.SharedKeys.v27820, maskMove131), (EN.Certificate.SharedKeys.v27886, maskMove103), (EN.Certificate.SharedKeys.v29011, maskMove122), (EN.Certificate.SharedKeys.v29054, maskMove104), (EN.Certificate.SharedKeys.v29395, maskMove132), (EN.Certificate.SharedKeys.v29473, maskMove107), (EN.Certificate.SharedKeys.v29551, maskMove124), (EN.Certificate.SharedKeys.v29642, maskMove108)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-912969) 67108864, #[(⟨6, 695, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6823, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05286, maskMove76), (EN.Certificate.SharedKeys.v17952, maskMove133), (EN.Certificate.SharedKeys.v18175, maskMove81), (EN.Certificate.SharedKeys.v18480, maskMove111), (EN.Certificate.SharedKeys.v18902, maskMove82), (EN.Certificate.SharedKeys.v21870, maskMove126), (EN.Certificate.SharedKeys.v22000, maskMove83), (EN.Certificate.SharedKeys.v22556, maskMove112), (EN.Certificate.SharedKeys.v22624, maskMove84), (EN.Certificate.SharedKeys.v25679, maskMove134), (EN.Certificate.SharedKeys.v25710, maskMove89), (EN.Certificate.SharedKeys.v25887, maskMove115), (EN.Certificate.SharedKeys.v25937, maskMove90), (EN.Certificate.SharedKeys.v26168, maskMove128), (EN.Certificate.SharedKeys.v26234, maskMove91), (EN.Certificate.SharedKeys.v26857, maskMove116), (EN.Certificate.SharedKeys.v26935, maskMove92), (EN.Certificate.SharedKeys.v25995, maskMove135), (EN.Certificate.SharedKeys.v26556, maskMove97), (EN.Certificate.SharedKeys.v26129, maskMove119), (EN.Certificate.SharedKeys.v26677, maskMove98), (EN.Certificate.SharedKeys.v28151, maskMove130), (EN.Certificate.SharedKeys.v28217, maskMove99), (EN.Certificate.SharedKeys.v28936, maskMove120), (EN.Certificate.SharedKeys.v28982, maskMove100), (EN.Certificate.SharedKeys.v29119, maskMove136), (EN.Certificate.SharedKeys.v29185, maskMove105), (EN.Certificate.SharedKeys.v29251, maskMove123), (EN.Certificate.SharedKeys.v29329, maskMove106), (EN.Certificate.SharedKeys.v29395, maskMove132), (EN.Certificate.SharedKeys.v29473, maskMove107), (EN.Certificate.SharedKeys.v29551, maskMove124), (EN.Certificate.SharedKeys.v29642, maskMove108)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05408
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05424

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
  source := 526679
  destination := 6830
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 526711
  destination := 6845
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 527703
  destination := 39539
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 527735
  destination := 39543
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 543063
  destination := 7093
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 543095
  destination := 7101
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 544087
  destination := 39667
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 544119
  destination := 39671
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 657751
  destination := 43821
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 657783
  destination := 43823
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 658775
  destination := 43885
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 658807
  destination := 43887
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 674135
  destination := 43894
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 674167
  destination := 43895
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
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
  level := 5
  source := 1050967
  destination := 39526
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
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
  source := 1051991
  destination := 39542
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 1052023
  destination := 41959
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 1067351
  destination := 42219
  witness := ⟨#[1, 2, 0, 6, 5, 3, 4], #[2, 0, 1, 5, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 1067383
  destination := 42223
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 1068375
  destination := 43879
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 1068407
  destination := 44007
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1182039
  destination := 43889
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1182071
  destination := 44009
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1183063
  destination := 43893
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1183095
  destination := 44011
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1198423
  destination := 44462
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1198455
  destination := 44463
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1199447
  destination := 44526
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1199479
  destination := 44527
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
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
  source := 2667
  destination := 695
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 4
  source := 2683
  destination := 763
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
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
  source := 10859
  destination := 1781
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 10875
  destination := 1789
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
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
  source := 19051
  destination := 1885
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 19067
  destination := 5943
  witness := ⟨#[2, 1, 0, 5, 4, 3], #[2, 1, 0, 5, 4, 3]⟩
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
  source := 27243
  destination := 6010
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 27259
  destination := 6011
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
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
  source := 891
  destination := 763
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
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
  source := 9083
  destination := 1789
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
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
  source := 17275
  destination := 5943
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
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
  source := 25467
  destination := 6011
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 875
  destination := 695
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 9067
  destination := 1781
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 17259
  destination := 1885
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 25451
  destination := 6010
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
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
  source := 3415
  destination := 2547
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 19799
  destination := 6891
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 134487
  destination := 6893
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 150871
  destination := 39659
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 18775
  destination := 2923
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 149847
  destination := 39527
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 1067351
  destination := 42219
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 133463
  destination := 6823
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 3
  source := 119
  destination := 63
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 3
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 3
  source := 375
  destination := 223
  witness := ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 3
  source := 383
  destination := 255
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 3
  source := 631
  destination := 223
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 3
  source := 639
  destination := 255
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 3
  source := 887
  destination := 495
  witness := ⟨#[1, 0, 3, 4, 2], #[1, 0, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 3
  source := 895
  destination := 511
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 3
  source := 567
  destination := 187
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 3
  source := 575
  destination := 223
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 3
  source := 823
  destination := 254
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 3
  source := 831
  destination := 495
  witness := ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 3
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 3
  source := 319
  destination := 223
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-277781) 67108864, #[(⟨6, 695, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6830, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05285, maskMove0), (EN.Certificate.SharedKeys.v18125, maskMove1), (EN.Certificate.SharedKeys.v18303, maskMove2), (EN.Certificate.SharedKeys.v22112, maskMove3), (EN.Certificate.SharedKeys.v22276, maskMove4), (EN.Certificate.SharedKeys.v19057, maskMove5), (EN.Certificate.SharedKeys.v19229, maskMove6), (EN.Certificate.SharedKeys.v22758, maskMove7), (EN.Certificate.SharedKeys.v22847, maskMove8), (EN.Certificate.SharedKeys.v25679, maskMove9), (EN.Certificate.SharedKeys.v25710, maskMove10), (EN.Certificate.SharedKeys.v25887, maskMove11), (EN.Certificate.SharedKeys.v25937, maskMove12), (EN.Certificate.SharedKeys.v26168, maskMove13), (EN.Certificate.SharedKeys.v26234, maskMove14), (EN.Certificate.SharedKeys.v26857, maskMove15), (EN.Certificate.SharedKeys.v26935, maskMove16), (EN.Certificate.SharedKeys.v27516, maskMove17), (EN.Certificate.SharedKeys.v27571, maskMove18), (EN.Certificate.SharedKeys.v28319, maskMove19), (EN.Certificate.SharedKeys.v28385, maskMove20), (EN.Certificate.SharedKeys.v27820, maskMove21), (EN.Certificate.SharedKeys.v27886, maskMove22), (EN.Certificate.SharedKeys.v29011, maskMove23), (EN.Certificate.SharedKeys.v29054, maskMove24), (EN.Certificate.SharedKeys.v29119, maskMove25), (EN.Certificate.SharedKeys.v29185, maskMove26), (EN.Certificate.SharedKeys.v29251, maskMove27), (EN.Certificate.SharedKeys.v29329, maskMove28), (EN.Certificate.SharedKeys.v29395, maskMove29), (EN.Certificate.SharedKeys.v29473, maskMove30), (EN.Certificate.SharedKeys.v29551, maskMove31), (EN.Certificate.SharedKeys.v29642, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-510561) 67108864, #[(⟨6, 695, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39526, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05284, maskMove0), (EN.Certificate.SharedKeys.v21834, maskMove33), (EN.Certificate.SharedKeys.v24185, maskMove34), (EN.Certificate.SharedKeys.v22240, maskMove35), (EN.Certificate.SharedKeys.v24246, maskMove36), (EN.Certificate.SharedKeys.v24649, maskMove37), (EN.Certificate.SharedKeys.v24806, maskMove38), (EN.Certificate.SharedKeys.v25796, maskMove39), (EN.Certificate.SharedKeys.v26469, maskMove40), (EN.Certificate.SharedKeys.v25995, maskMove41), (EN.Certificate.SharedKeys.v26556, maskMove42), (EN.Certificate.SharedKeys.v26129, maskMove43), (EN.Certificate.SharedKeys.v26677, maskMove44), (EN.Certificate.SharedKeys.v28151, maskMove45), (EN.Certificate.SharedKeys.v28217, maskMove46), (EN.Certificate.SharedKeys.v28936, maskMove47), (EN.Certificate.SharedKeys.v28982, maskMove48), (EN.Certificate.SharedKeys.v27516, maskMove17), (EN.Certificate.SharedKeys.v27571, maskMove18), (EN.Certificate.SharedKeys.v28319, maskMove19), (EN.Certificate.SharedKeys.v28385, maskMove20), (EN.Certificate.SharedKeys.v27820, maskMove21), (EN.Certificate.SharedKeys.v27886, maskMove22), (EN.Certificate.SharedKeys.v29011, maskMove23), (EN.Certificate.SharedKeys.v29054, maskMove24), (EN.Certificate.SharedKeys.v29119, maskMove25), (EN.Certificate.SharedKeys.v29185, maskMove26), (EN.Certificate.SharedKeys.v29251, maskMove27), (EN.Certificate.SharedKeys.v29329, maskMove28), (EN.Certificate.SharedKeys.v29395, maskMove29), (EN.Certificate.SharedKeys.v29473, maskMove30), (EN.Certificate.SharedKeys.v29551, maskMove31), (EN.Certificate.SharedKeys.v29642, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-956461) 67108864, #[(⟨5, 187, 3, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 187, 3, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 695, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5879, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02174, maskMove49), (EN.Certificate.SharedKeys.v05296, maskMove50), (EN.Certificate.SharedKeys.v06562, maskMove51), (EN.Certificate.SharedKeys.v07496, maskMove52), (EN.Certificate.SharedKeys.v09012, maskMove53), (EN.Certificate.SharedKeys.v08780, maskMove54), (EN.Certificate.SharedKeys.v09289, maskMove55), (EN.Certificate.SharedKeys.v12070, maskMove56), (EN.Certificate.SharedKeys.v12190, maskMove57), (EN.Certificate.SharedKeys.v09847, maskMove58), (EN.Certificate.SharedKeys.v12638, maskMove59), (EN.Certificate.SharedKeys.v10994, maskMove60), (EN.Certificate.SharedKeys.v13415, maskMove61), (EN.Certificate.SharedKeys.v13589, maskMove62), (EN.Certificate.SharedKeys.v13792, maskMove63), (EN.Certificate.SharedKeys.v14015, maskMove64), (EN.Certificate.SharedKeys.v14291, maskMove65)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-268193) 33554432, #[(⟨5, 187, 3, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 187, 3, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 635, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02179, maskMove49), (EN.Certificate.SharedKeys.v04611, maskMove66), (EN.Certificate.SharedKeys.v06561, maskMove67), (EN.Certificate.SharedKeys.v06562, maskMove51), (EN.Certificate.SharedKeys.v09012, maskMove53), (EN.Certificate.SharedKeys.v06763, maskMove68), (EN.Certificate.SharedKeys.v09287, maskMove69), (EN.Certificate.SharedKeys.v09289, maskMove55), (EN.Certificate.SharedKeys.v12190, maskMove57), (EN.Certificate.SharedKeys.v12362, maskMove70), (EN.Certificate.SharedKeys.v12637, maskMove71), (EN.Certificate.SharedKeys.v12638, maskMove59), (EN.Certificate.SharedKeys.v13415, maskMove61), (EN.Certificate.SharedKeys.v12956, maskMove72), (EN.Certificate.SharedKeys.v13790, maskMove73), (EN.Certificate.SharedKeys.v13792, maskMove63), (EN.Certificate.SharedKeys.v14291, maskMove65)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-2046863) 67108864, #[(⟨5, 187, 3, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 187, 3, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 695, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 4, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02175, maskMove49), (EN.Certificate.SharedKeys.v05294, maskMove74), (EN.Certificate.SharedKeys.v06561, maskMove67), (EN.Certificate.SharedKeys.v07496, maskMove52), (EN.Certificate.SharedKeys.v09012, maskMove53), (EN.Certificate.SharedKeys.v08778, maskMove75), (EN.Certificate.SharedKeys.v09287, maskMove69), (EN.Certificate.SharedKeys.v12070, maskMove56), (EN.Certificate.SharedKeys.v12190, maskMove57), (EN.Certificate.SharedKeys.v09846, maskMove76), (EN.Certificate.SharedKeys.v12637, maskMove71), (EN.Certificate.SharedKeys.v10994, maskMove60), (EN.Certificate.SharedKeys.v13415, maskMove61), (EN.Certificate.SharedKeys.v13587, maskMove77), (EN.Certificate.SharedKeys.v13790, maskMove73), (EN.Certificate.SharedKeys.v14015, maskMove64), (EN.Certificate.SharedKeys.v14291, maskMove65)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-3117087) 67108864, #[(⟨5, 187, 3, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 187, 3, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 758, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 4, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02173, maskMove49), (EN.Certificate.SharedKeys.v05877, maskMove78), (EN.Certificate.SharedKeys.v06763, maskMove68), (EN.Certificate.SharedKeys.v08778, maskMove75), (EN.Certificate.SharedKeys.v09287, maskMove69), (EN.Certificate.SharedKeys.v08780, maskMove54), (EN.Certificate.SharedKeys.v09289, maskMove55), (EN.Certificate.SharedKeys.v12070, maskMove56), (EN.Certificate.SharedKeys.v12190, maskMove57), (EN.Certificate.SharedKeys.v12814, maskMove79), (EN.Certificate.SharedKeys.v12956, maskMove72), (EN.Certificate.SharedKeys.v13587, maskMove77), (EN.Certificate.SharedKeys.v13790, maskMove73), (EN.Certificate.SharedKeys.v13589, maskMove62), (EN.Certificate.SharedKeys.v13792, maskMove63), (EN.Certificate.SharedKeys.v14015, maskMove64), (EN.Certificate.SharedKeys.v14291, maskMove65)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1630545) 67108864, #[(⟨5, 187, 3, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 187, 3, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1780, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 4, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02172, maskMove49), (EN.Certificate.SharedKeys.v08554, maskMove80), (EN.Certificate.SharedKeys.v12362, maskMove70), (EN.Certificate.SharedKeys.v09846, maskMove76), (EN.Certificate.SharedKeys.v12637, maskMove71), (EN.Certificate.SharedKeys.v09847, maskMove58), (EN.Certificate.SharedKeys.v12638, maskMove59), (EN.Certificate.SharedKeys.v10994, maskMove60), (EN.Certificate.SharedKeys.v13415, maskMove61), (EN.Certificate.SharedKeys.v12814, maskMove79), (EN.Certificate.SharedKeys.v12956, maskMove72), (EN.Certificate.SharedKeys.v13587, maskMove77), (EN.Certificate.SharedKeys.v13790, maskMove73), (EN.Certificate.SharedKeys.v13589, maskMove62), (EN.Certificate.SharedKeys.v13792, maskMove63), (EN.Certificate.SharedKeys.v14015, maskMove64), (EN.Certificate.SharedKeys.v14291, maskMove65)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-12861) 33554432, #[(⟨6, 695, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05296, maskMove0), (EN.Certificate.SharedKeys.v16315, maskMove81), (EN.Certificate.SharedKeys.v16984, maskMove82), (EN.Certificate.SharedKeys.v17086, maskMove83), (EN.Certificate.SharedKeys.v18573, maskMove84), (EN.Certificate.SharedKeys.v18176, maskMove85), (EN.Certificate.SharedKeys.v18904, maskMove86), (EN.Certificate.SharedKeys.v22001, maskMove87), (EN.Certificate.SharedKeys.v22626, maskMove88), (EN.Certificate.SharedKeys.v18305, maskMove2), (EN.Certificate.SharedKeys.v22279, maskMove4), (EN.Certificate.SharedKeys.v19231, maskMove6), (EN.Certificate.SharedKeys.v22850, maskMove8), (EN.Certificate.SharedKeys.v25711, maskMove10), (EN.Certificate.SharedKeys.v25938, maskMove12), (EN.Certificate.SharedKeys.v26236, maskMove14), (EN.Certificate.SharedKeys.v26936, maskMove16), (EN.Certificate.SharedKeys.v24191, maskMove34), (EN.Certificate.SharedKeys.v24253, maskMove36), (EN.Certificate.SharedKeys.v24809, maskMove38), (EN.Certificate.SharedKeys.v26477, maskMove40), (EN.Certificate.SharedKeys.v26564, maskMove42), (EN.Certificate.SharedKeys.v26685, maskMove44), (EN.Certificate.SharedKeys.v28218, maskMove46), (EN.Certificate.SharedKeys.v28983, maskMove48), (EN.Certificate.SharedKeys.v27573, maskMove18), (EN.Certificate.SharedKeys.v28387, maskMove20), (EN.Certificate.SharedKeys.v27888, maskMove22), (EN.Certificate.SharedKeys.v29056, maskMove24), (EN.Certificate.SharedKeys.v29186, maskMove26), (EN.Certificate.SharedKeys.v29330, maskMove28), (EN.Certificate.SharedKeys.v29474, maskMove30), (EN.Certificate.SharedKeys.v29643, maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (70521) 8388608, #[(⟨6, 695, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05295, maskMove0), (EN.Certificate.SharedKeys.v16452, maskMove89), (EN.Certificate.SharedKeys.v16984, maskMove82), (EN.Certificate.SharedKeys.v18416, maskMove90), (EN.Certificate.SharedKeys.v18573, maskMove84), (EN.Certificate.SharedKeys.v18493, maskMove91), (EN.Certificate.SharedKeys.v18904, maskMove86), (EN.Certificate.SharedKeys.v22558, maskMove92), (EN.Certificate.SharedKeys.v22626, maskMove88), (EN.Certificate.SharedKeys.v22114, maskMove3), (EN.Certificate.SharedKeys.v22279, maskMove4), (EN.Certificate.SharedKeys.v22762, maskMove7), (EN.Certificate.SharedKeys.v22850, maskMove8), (EN.Certificate.SharedKeys.v25888, maskMove11), (EN.Certificate.SharedKeys.v25938, maskMove12), (EN.Certificate.SharedKeys.v26858, maskMove15), (EN.Certificate.SharedKeys.v26936, maskMove16), (EN.Certificate.SharedKeys.v22253, maskMove35), (EN.Certificate.SharedKeys.v24253, maskMove36), (EN.Certificate.SharedKeys.v25811, maskMove39), (EN.Certificate.SharedKeys.v26477, maskMove40), (EN.Certificate.SharedKeys.v26136, maskMove43), (EN.Certificate.SharedKeys.v26685, maskMove44), (EN.Certificate.SharedKeys.v28937, maskMove47), (EN.Certificate.SharedKeys.v28983, maskMove48), (EN.Certificate.SharedKeys.v28321, maskMove19), (EN.Certificate.SharedKeys.v28387, maskMove20), (EN.Certificate.SharedKeys.v29013, maskMove23), (EN.Certificate.SharedKeys.v29056, maskMove24), (EN.Certificate.SharedKeys.v29252, maskMove27), (EN.Certificate.SharedKeys.v29330, maskMove28), (EN.Certificate.SharedKeys.v29552, maskMove31), (EN.Certificate.SharedKeys.v29643, maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-910779) 67108864, #[(⟨6, 695, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2923, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05294, maskMove0), (EN.Certificate.SharedKeys.v16879, maskMove93), (EN.Certificate.SharedKeys.v17086, maskMove83), (EN.Certificate.SharedKeys.v18416, maskMove90), (EN.Certificate.SharedKeys.v18573, maskMove84), (EN.Certificate.SharedKeys.v21871, maskMove94), (EN.Certificate.SharedKeys.v22001, maskMove87), (EN.Certificate.SharedKeys.v22558, maskMove92), (EN.Certificate.SharedKeys.v22626, maskMove88), (EN.Certificate.SharedKeys.v19060, maskMove5), (EN.Certificate.SharedKeys.v19231, maskMove6), (EN.Certificate.SharedKeys.v22762, maskMove7), (EN.Certificate.SharedKeys.v22850, maskMove8), (EN.Certificate.SharedKeys.v26170, maskMove13), (EN.Certificate.SharedKeys.v26236, maskMove14), (EN.Certificate.SharedKeys.v26858, maskMove15), (EN.Certificate.SharedKeys.v26936, maskMove16), (EN.Certificate.SharedKeys.v24652, maskMove95), (EN.Certificate.SharedKeys.v24809, maskMove38), (EN.Certificate.SharedKeys.v25811, maskMove39), (EN.Certificate.SharedKeys.v26477, maskMove40), (EN.Certificate.SharedKeys.v28152, maskMove45), (EN.Certificate.SharedKeys.v28218, maskMove46), (EN.Certificate.SharedKeys.v28937, maskMove47), (EN.Certificate.SharedKeys.v28983, maskMove48), (EN.Certificate.SharedKeys.v27822, maskMove21), (EN.Certificate.SharedKeys.v27888, maskMove22), (EN.Certificate.SharedKeys.v29013, maskMove23), (EN.Certificate.SharedKeys.v29056, maskMove24), (EN.Certificate.SharedKeys.v29396, maskMove29), (EN.Certificate.SharedKeys.v29474, maskMove30), (EN.Certificate.SharedKeys.v29552, maskMove31), (EN.Certificate.SharedKeys.v29643, maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-41459) 16777216, #[(⟨6, 695, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6823, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05293, maskMove0), (EN.Certificate.SharedKeys.v17953, maskMove96), (EN.Certificate.SharedKeys.v18176, maskMove85), (EN.Certificate.SharedKeys.v18493, maskMove91), (EN.Certificate.SharedKeys.v18904, maskMove86), (EN.Certificate.SharedKeys.v21871, maskMove94), (EN.Certificate.SharedKeys.v22001, maskMove87), (EN.Certificate.SharedKeys.v22558, maskMove92), (EN.Certificate.SharedKeys.v22626, maskMove88), (EN.Certificate.SharedKeys.v25680, maskMove9), (EN.Certificate.SharedKeys.v25711, maskMove10), (EN.Certificate.SharedKeys.v25888, maskMove11), (EN.Certificate.SharedKeys.v25938, maskMove12), (EN.Certificate.SharedKeys.v26170, maskMove13), (EN.Certificate.SharedKeys.v26236, maskMove14), (EN.Certificate.SharedKeys.v26858, maskMove15), (EN.Certificate.SharedKeys.v26936, maskMove16), (EN.Certificate.SharedKeys.v26002, maskMove41), (EN.Certificate.SharedKeys.v26564, maskMove42), (EN.Certificate.SharedKeys.v26136, maskMove43), (EN.Certificate.SharedKeys.v26685, maskMove44), (EN.Certificate.SharedKeys.v28152, maskMove45), (EN.Certificate.SharedKeys.v28218, maskMove46), (EN.Certificate.SharedKeys.v28937, maskMove47), (EN.Certificate.SharedKeys.v28983, maskMove48), (EN.Certificate.SharedKeys.v29120, maskMove25), (EN.Certificate.SharedKeys.v29186, maskMove26), (EN.Certificate.SharedKeys.v29252, maskMove27), (EN.Certificate.SharedKeys.v29330, maskMove28), (EN.Certificate.SharedKeys.v29396, maskMove29), (EN.Certificate.SharedKeys.v29474, maskMove30), (EN.Certificate.SharedKeys.v29552, maskMove31), (EN.Certificate.SharedKeys.v29643, maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-168209) 16777216, #[(⟨6, 695, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6830, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05292, maskMove0), (EN.Certificate.SharedKeys.v18123, maskMove1), (EN.Certificate.SharedKeys.v18305, maskMove2), (EN.Certificate.SharedKeys.v22114, maskMove3), (EN.Certificate.SharedKeys.v22279, maskMove4), (EN.Certificate.SharedKeys.v19060, maskMove5), (EN.Certificate.SharedKeys.v19231, maskMove6), (EN.Certificate.SharedKeys.v22762, maskMove7), (EN.Certificate.SharedKeys.v22850, maskMove8), (EN.Certificate.SharedKeys.v25680, maskMove9), (EN.Certificate.SharedKeys.v25711, maskMove10), (EN.Certificate.SharedKeys.v25888, maskMove11), (EN.Certificate.SharedKeys.v25938, maskMove12), (EN.Certificate.SharedKeys.v26170, maskMove13), (EN.Certificate.SharedKeys.v26236, maskMove14), (EN.Certificate.SharedKeys.v26858, maskMove15), (EN.Certificate.SharedKeys.v26936, maskMove16), (EN.Certificate.SharedKeys.v27518, maskMove17), (EN.Certificate.SharedKeys.v27573, maskMove18), (EN.Certificate.SharedKeys.v28321, maskMove19), (EN.Certificate.SharedKeys.v28387, maskMove20), (EN.Certificate.SharedKeys.v27822, maskMove21), (EN.Certificate.SharedKeys.v27888, maskMove22), (EN.Certificate.SharedKeys.v29013, maskMove23), (EN.Certificate.SharedKeys.v29056, maskMove24), (EN.Certificate.SharedKeys.v29120, maskMove25), (EN.Certificate.SharedKeys.v29186, maskMove26), (EN.Certificate.SharedKeys.v29252, maskMove27), (EN.Certificate.SharedKeys.v29330, maskMove28), (EN.Certificate.SharedKeys.v29396, maskMove29), (EN.Certificate.SharedKeys.v29474, maskMove30), (EN.Certificate.SharedKeys.v29552, maskMove31), (EN.Certificate.SharedKeys.v29643, maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (1019535) 67108864, #[(⟨6, 695, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39526, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05291, maskMove0), (EN.Certificate.SharedKeys.v21840, maskMove33), (EN.Certificate.SharedKeys.v24191, maskMove34), (EN.Certificate.SharedKeys.v22253, maskMove35), (EN.Certificate.SharedKeys.v24253, maskMove36), (EN.Certificate.SharedKeys.v24652, maskMove95), (EN.Certificate.SharedKeys.v24809, maskMove38), (EN.Certificate.SharedKeys.v25811, maskMove39), (EN.Certificate.SharedKeys.v26477, maskMove40), (EN.Certificate.SharedKeys.v26002, maskMove41), (EN.Certificate.SharedKeys.v26564, maskMove42), (EN.Certificate.SharedKeys.v26136, maskMove43), (EN.Certificate.SharedKeys.v26685, maskMove44), (EN.Certificate.SharedKeys.v28152, maskMove45), (EN.Certificate.SharedKeys.v28218, maskMove46), (EN.Certificate.SharedKeys.v28937, maskMove47), (EN.Certificate.SharedKeys.v28983, maskMove48), (EN.Certificate.SharedKeys.v27518, maskMove17), (EN.Certificate.SharedKeys.v27573, maskMove18), (EN.Certificate.SharedKeys.v28321, maskMove19), (EN.Certificate.SharedKeys.v28387, maskMove20), (EN.Certificate.SharedKeys.v27822, maskMove21), (EN.Certificate.SharedKeys.v27888, maskMove22), (EN.Certificate.SharedKeys.v29013, maskMove23), (EN.Certificate.SharedKeys.v29056, maskMove24), (EN.Certificate.SharedKeys.v29120, maskMove25), (EN.Certificate.SharedKeys.v29186, maskMove26), (EN.Certificate.SharedKeys.v29252, maskMove27), (EN.Certificate.SharedKeys.v29330, maskMove28), (EN.Certificate.SharedKeys.v29396, maskMove29), (EN.Certificate.SharedKeys.v29474, maskMove30), (EN.Certificate.SharedKeys.v29552, maskMove31), (EN.Certificate.SharedKeys.v29643, maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 1), (0, 2), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-81877) 8388608, #[(⟨4, 31, 0, 1, #[0, 1, 0, 1]⟩, 1), (⟨4, 31, 0, 1, #[0, 2, 0, 1]⟩, -1), (⟨5, 63, 0, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 6, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 127, 0, 1, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 255, 0, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 0, 5, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 0, 1, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 511, 0, 2, #[0, 1, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00557, maskMove97), (EN.Certificate.SharedKeys.v01516, maskMove98), (EN.Certificate.SharedKeys.v01767, maskMove99), (EN.Certificate.SharedKeys.v02877, maskMove100), (EN.Certificate.SharedKeys.v03297, maskMove101), (EN.Certificate.SharedKeys.v02900, maskMove102), (EN.Certificate.SharedKeys.v03316, maskMove103), (EN.Certificate.SharedKeys.v03577, maskMove104), (EN.Certificate.SharedKeys.v03676, maskMove105)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 1), (0, 2), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-533429) 33554432, #[(⟨4, 31, 0, 1, #[0, 1, 0, 1]⟩, 1), (⟨4, 31, 0, 1, #[0, 1, 0, 2]⟩, -1), (⟨5, 187, 4, 5, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 255, 0, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 5, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 0, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 1, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00552, maskMove97), (EN.Certificate.SharedKeys.v02236, maskMove106), (EN.Certificate.SharedKeys.v02853, maskMove107), (EN.Certificate.SharedKeys.v02900, maskMove102), (EN.Certificate.SharedKeys.v03316, maskMove103), (EN.Certificate.SharedKeys.v03209, maskMove108), (EN.Certificate.SharedKeys.v03555, maskMove109), (EN.Certificate.SharedKeys.v03577, maskMove104), (EN.Certificate.SharedKeys.v03676, maskMove105)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 1), (0, 2), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-784347) 67108864, #[(⟨4, 31, 0, 1, #[0, 1, 0, 1]⟩, 1), (⟨4, 31, 0, 1, #[1, 1, 0, 1]⟩, -1), (⟨5, 63, 0, 1, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 127, 0, 1, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 3, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 255, 0, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 1, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 255, 0, 1, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 495, 0, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 1, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00567, maskMove97), (EN.Certificate.SharedKeys.v01474, maskMove110), (EN.Certificate.SharedKeys.v01767, maskMove99), (EN.Certificate.SharedKeys.v02812, maskMove111), (EN.Certificate.SharedKeys.v03297, maskMove101), (EN.Certificate.SharedKeys.v02853, maskMove107), (EN.Certificate.SharedKeys.v03316, maskMove103), (EN.Certificate.SharedKeys.v03555, maskMove109), (EN.Certificate.SharedKeys.v03676, maskMove105)]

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

end EN.Certificate.ReplayDegreeRows.Rows05424
end
