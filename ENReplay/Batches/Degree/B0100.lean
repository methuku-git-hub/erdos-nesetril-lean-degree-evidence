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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P002
public import ENReplay.Keys.P004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
public import ENReplay.Keys.P010
public import ENReplay.Keys.P011
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P022
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P034
public import ENReplay.Keys.P037
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P041
public import ENReplay.Keys.P044
public import ENReplay.Keys.P045
public import ENReplay.Keys.P050
public import ENReplay.Keys.P051
public import ENReplay.Keys.P052
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063
public import ENReplay.Keys.P008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759
public import ENReplay.Keys.P014
public import ENReplay.Keys.P053

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows06400

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 4
  source := 758
  destination := 758
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 5
  source := 526806
  destination := 39532
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 526838
  destination := 39548
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 527830
  destination := 41964
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 527862
  destination := 41966
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 543190
  destination := 43889
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 543222
  destination := 43894
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 544214
  destination := 44012
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 544246
  destination := 44014
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 657878
  destination := 43889
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 657910
  destination := 43894
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 658902
  destination := 44012
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 658934
  destination := 44014
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 674262
  destination := 48044
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 674294
  destination := 48045
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 675286
  destination := 48108
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 675318
  destination := 48109
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1575382
  destination := 48560
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1575414
  destination := 48561
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1576406
  destination := 48561
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1576438
  destination := 48563
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1591766
  destination := 48564
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1591798
  destination := 48565
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1592790
  destination := 48565
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1592822
  destination := 48567
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1706454
  destination := 48564
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1706486
  destination := 48565
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1707478
  destination := 48565
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1707510
  destination := 48567
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1722838
  destination := 48572
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1722870
  destination := 48573
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1723862
  destination := 48573
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1723894
  destination := 48575
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 3
  source := 187
  destination := 187
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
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
  source := 2683
  destination := 763
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 4
  source := 2939
  destination := 1783
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 4
  source := 8827
  destination := 766
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 4
  source := 9083
  destination := 1789
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 4
  source := 10875
  destination := 1789
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 4
  source := 11131
  destination := 5879
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 4
  source := 17019
  destination := 5911
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 4
  source := 17275
  destination := 5943
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 4
  source := 19067
  destination := 5943
  witness := ⟨#[2, 1, 0, 5, 4, 3], #[2, 1, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 4
  source := 19323
  destination := 6007
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 4
  source := 25211
  destination := 5949
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 4
  source := 25467
  destination := 6011
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 4
  source := 27259
  destination := 6011
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 4
  source := 27515
  destination := 6015
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 4
  source := 8811
  destination := 758
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 4
  source := 9067
  destination := 1781
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 4
  source := 10859
  destination := 1781
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 4
  source := 11115
  destination := 5875
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 4
  source := 25195
  destination := 5948
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 25451
  destination := 6010
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 4
  source := 27243
  destination := 6010
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 4
  source := 27499
  destination := 6014
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 3
  source := 187
  destination := 187
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 875
  destination := 695
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 2923
  destination := 955
  witness := ⟨#[2, 0, 1, 5, 3, 4], #[1, 2, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 17259
  destination := 1885
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 19307
  destination := 2013
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 17003
  destination := 1780
  witness := ⟨#[3, 1, 2, 4, 0, 5], #[4, 1, 2, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 19051
  destination := 1885
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 758
  destination := 758
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 2550
  destination := 2550
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 3574
  destination := 3054
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 18934
  destination := 6894
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 19958
  destination := 7150
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 133622
  destination := 6894
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 134646
  destination := 7150
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 150006
  destination := 39662
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 151030
  destination := 39918
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1051126
  destination := 41964
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1052150
  destination := 41966
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1067510
  destination := 44012
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1068534
  destination := 44014
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1182198
  destination := 44012
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1183222
  destination := 44014
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1198582
  destination := 48108
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 1199606
  destination := 48109
  witness := ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 3542
  destination := 2550
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 19926
  destination := 6894
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 134614
  destination := 6894
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 150998
  destination := 39662
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 1052118
  destination := 39548
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1068502
  destination := 43894
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1183190
  destination := 43894
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 1199574
  destination := 48045
  witness := ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 758
  destination := 758
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 18902
  destination := 6823
  witness := ⟨#[1, 2, 0, 3, 4, 5, 6], #[2, 0, 1, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 149974
  destination := 39654
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 1067478
  destination := 43889
  witness := ⟨#[2, 0, 1, 5, 6, 3, 4], #[1, 2, 0, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 1198550
  destination := 48044
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 1051094
  destination := 39532
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 1182166
  destination := 43889
  witness := ⟨#[2, 0, 5, 1, 6, 3, 4], #[1, 3, 0, 5, 6, 2, 4]⟩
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
  level := 3
  source := 311
  destination := 187
  witness := ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 3
  source := 319
  destination := 223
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
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 3
  source := 823
  destination := 254
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 3
  source := 831
  destination := 495
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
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
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 3
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 3
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 3
  source := 575
  destination := 223
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 3
  source := 639
  destination := 255
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨758, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-1504193) 33554432, #[(⟨6, 758, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39532, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43894, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44012, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44014, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48044, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48563, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48565, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48567, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48572, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48575, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05871, maskMove0), (EN.Certificate.SharedKeys.v21912, maskMove1), (EN.Certificate.SharedKeys.v22342, maskMove2), (EN.Certificate.SharedKeys.v24277, maskMove3), (EN.Certificate.SharedKeys.v24345, maskMove4), (EN.Certificate.SharedKeys.v26003, maskMove5), (EN.Certificate.SharedKeys.v26190, maskMove6), (EN.Certificate.SharedKeys.v26741, maskMove7), (EN.Certificate.SharedKeys.v26873, maskMove8), (EN.Certificate.SharedKeys.v26003, maskMove9), (EN.Certificate.SharedKeys.v26190, maskMove10), (EN.Certificate.SharedKeys.v26741, maskMove11), (EN.Certificate.SharedKeys.v26873, maskMove12), (EN.Certificate.SharedKeys.v30311, maskMove13), (EN.Certificate.SharedKeys.v30346, maskMove14), (EN.Certificate.SharedKeys.v30759, maskMove15), (EN.Certificate.SharedKeys.v30801, maskMove16), (EN.Certificate.SharedKeys.v31307, maskMove17), (EN.Certificate.SharedKeys.v31340, maskMove18), (EN.Certificate.SharedKeys.v31340, maskMove19), (EN.Certificate.SharedKeys.v31373, maskMove20), (EN.Certificate.SharedKeys.v31404, maskMove21), (EN.Certificate.SharedKeys.v31461, maskMove22), (EN.Certificate.SharedKeys.v31461, maskMove23), (EN.Certificate.SharedKeys.v31513, maskMove24), (EN.Certificate.SharedKeys.v31404, maskMove25), (EN.Certificate.SharedKeys.v31461, maskMove26), (EN.Certificate.SharedKeys.v31461, maskMove27), (EN.Certificate.SharedKeys.v31513, maskMove28), (EN.Certificate.SharedKeys.v31538, maskMove29), (EN.Certificate.SharedKeys.v31583, maskMove30), (EN.Certificate.SharedKeys.v31583, maskMove31), (EN.Certificate.SharedKeys.v31624, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex4 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨758, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-1504193) 33554432, #[(⟨6, 758, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39532, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44012, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43894, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44014, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48044, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48563, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48565, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48567, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48572, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48575, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05871, maskMove0), (EN.Certificate.SharedKeys.v21912, maskMove1), (EN.Certificate.SharedKeys.v22342, maskMove2), (EN.Certificate.SharedKeys.v24277, maskMove3), (EN.Certificate.SharedKeys.v24345, maskMove4), (EN.Certificate.SharedKeys.v26003, maskMove5), (EN.Certificate.SharedKeys.v26190, maskMove6), (EN.Certificate.SharedKeys.v26741, maskMove7), (EN.Certificate.SharedKeys.v26873, maskMove8), (EN.Certificate.SharedKeys.v26003, maskMove9), (EN.Certificate.SharedKeys.v26190, maskMove10), (EN.Certificate.SharedKeys.v26741, maskMove11), (EN.Certificate.SharedKeys.v26873, maskMove12), (EN.Certificate.SharedKeys.v30311, maskMove13), (EN.Certificate.SharedKeys.v30346, maskMove14), (EN.Certificate.SharedKeys.v30759, maskMove15), (EN.Certificate.SharedKeys.v30801, maskMove16), (EN.Certificate.SharedKeys.v31307, maskMove17), (EN.Certificate.SharedKeys.v31340, maskMove18), (EN.Certificate.SharedKeys.v31340, maskMove19), (EN.Certificate.SharedKeys.v31373, maskMove20), (EN.Certificate.SharedKeys.v31404, maskMove21), (EN.Certificate.SharedKeys.v31461, maskMove22), (EN.Certificate.SharedKeys.v31461, maskMove23), (EN.Certificate.SharedKeys.v31513, maskMove24), (EN.Certificate.SharedKeys.v31404, maskMove25), (EN.Certificate.SharedKeys.v31461, maskMove26), (EN.Certificate.SharedKeys.v31461, maskMove27), (EN.Certificate.SharedKeys.v31513, maskMove28), (EN.Certificate.SharedKeys.v31538, maskMove29), (EN.Certificate.SharedKeys.v31583, maskMove30), (EN.Certificate.SharedKeys.v31583, maskMove31), (EN.Certificate.SharedKeys.v31624, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex4 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 4), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (95603) 33554432, #[(⟨5, 187, 3, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 3, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 635, 3, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 766, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 5, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1789, 4, 6, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1783, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5911, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 4, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6011, 4, 10, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6007, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 8, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02178, maskMove33), (EN.Certificate.SharedKeys.v04610, maskMove34), (EN.Certificate.SharedKeys.v06560, maskMove35), (EN.Certificate.SharedKeys.v06560, maskMove36), (EN.Certificate.SharedKeys.v09010, maskMove37), (EN.Certificate.SharedKeys.v06764, maskMove38), (EN.Certificate.SharedKeys.v09288, maskMove39), (EN.Certificate.SharedKeys.v09288, maskMove40), (EN.Certificate.SharedKeys.v12188, maskMove41), (EN.Certificate.SharedKeys.v12361, maskMove42), (EN.Certificate.SharedKeys.v12633, maskMove43), (EN.Certificate.SharedKeys.v12633, maskMove44), (EN.Certificate.SharedKeys.v13411, maskMove45), (EN.Certificate.SharedKeys.v12957, maskMove46), (EN.Certificate.SharedKeys.v13791, maskMove47), (EN.Certificate.SharedKeys.v13791, maskMove48), (EN.Certificate.SharedKeys.v14290, maskMove49)]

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
  replayPatternAt 3 ⟨187, (0, 4), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-1531979) 67108864, #[(⟨5, 187, 3, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 3, 4, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 758, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 6, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1789, 4, 6, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 5875, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 4, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 10, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6011, 4, 10, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6014, 8, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 8, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02170, maskMove33), (EN.Certificate.SharedKeys.v05878, maskMove50), (EN.Certificate.SharedKeys.v06764, maskMove38), (EN.Certificate.SharedKeys.v08779, maskMove51), (EN.Certificate.SharedKeys.v09288, maskMove39), (EN.Certificate.SharedKeys.v08779, maskMove52), (EN.Certificate.SharedKeys.v09288, maskMove40), (EN.Certificate.SharedKeys.v12069, maskMove53), (EN.Certificate.SharedKeys.v12188, maskMove41), (EN.Certificate.SharedKeys.v12815, maskMove54), (EN.Certificate.SharedKeys.v12957, maskMove46), (EN.Certificate.SharedKeys.v13588, maskMove55), (EN.Certificate.SharedKeys.v13791, maskMove47), (EN.Certificate.SharedKeys.v13588, maskMove56), (EN.Certificate.SharedKeys.v13791, maskMove48), (EN.Certificate.SharedKeys.v14014, maskMove57), (EN.Certificate.SharedKeys.v14290, maskMove49)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 4), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-431635) 16777216, #[(⟨5, 187, 3, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 3, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 695, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 4, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 4, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 4, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 4, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 8, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 8, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02173, maskMove58), (EN.Certificate.SharedKeys.v05293, maskMove59), (EN.Certificate.SharedKeys.v06560, maskMove35), (EN.Certificate.SharedKeys.v07493, maskMove60), (EN.Certificate.SharedKeys.v09010, maskMove37), (EN.Certificate.SharedKeys.v08779, maskMove51), (EN.Certificate.SharedKeys.v09288, maskMove39), (EN.Certificate.SharedKeys.v12069, maskMove53), (EN.Certificate.SharedKeys.v12188, maskMove41), (EN.Certificate.SharedKeys.v09842, maskMove61), (EN.Certificate.SharedKeys.v12633, maskMove43), (EN.Certificate.SharedKeys.v10990, maskMove62), (EN.Certificate.SharedKeys.v13411, maskMove45), (EN.Certificate.SharedKeys.v13588, maskMove55), (EN.Certificate.SharedKeys.v13791, maskMove47), (EN.Certificate.SharedKeys.v14014, maskMove57), (EN.Certificate.SharedKeys.v14290, maskMove49)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-431635) 16777216, #[(⟨5, 187, 3, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 3, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 695, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 4, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 4, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 4, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 4, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 8, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 8, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 4), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-489639) 67108864, #[(⟨5, 187, 3, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 3, 4, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1780, 2, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5911, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 4, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5943, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6010, 4, 10, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6011, 4, 10, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 2013, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 8, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 8, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02169, maskMove33), (EN.Certificate.SharedKeys.v08552, maskMove63), (EN.Certificate.SharedKeys.v12361, maskMove42), (EN.Certificate.SharedKeys.v09842, maskMove61), (EN.Certificate.SharedKeys.v12633, maskMove43), (EN.Certificate.SharedKeys.v09842, maskMove64), (EN.Certificate.SharedKeys.v12633, maskMove44), (EN.Certificate.SharedKeys.v10990, maskMove62), (EN.Certificate.SharedKeys.v13411, maskMove45), (EN.Certificate.SharedKeys.v12815, maskMove54), (EN.Certificate.SharedKeys.v12957, maskMove46), (EN.Certificate.SharedKeys.v13588, maskMove55), (EN.Certificate.SharedKeys.v13791, maskMove47), (EN.Certificate.SharedKeys.v13588, maskMove56), (EN.Certificate.SharedKeys.v13791, maskMove48), (EN.Certificate.SharedKeys.v14014, maskMove57), (EN.Certificate.SharedKeys.v14290, maskMove49)]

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
  replayPatternAt 4 ⟨758, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-109821) 16777216, #[(⟨6, 758, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7150, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39662, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39918, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44014, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48045, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44014, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48108, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48567, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48573, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05879, maskMove65), (EN.Certificate.SharedKeys.v16477, maskMove66), (EN.Certificate.SharedKeys.v17252, maskMove67), (EN.Certificate.SharedKeys.v18540, maskMove68), (EN.Certificate.SharedKeys.v19352, maskMove69), (EN.Certificate.SharedKeys.v18540, maskMove70), (EN.Certificate.SharedKeys.v19352, maskMove71), (EN.Certificate.SharedKeys.v22597, maskMove72), (EN.Certificate.SharedKeys.v23179, maskMove73), (EN.Certificate.SharedKeys.v22345, maskMove2), (EN.Certificate.SharedKeys.v24347, maskMove4), (EN.Certificate.SharedKeys.v26193, maskMove6), (EN.Certificate.SharedKeys.v26876, maskMove8), (EN.Certificate.SharedKeys.v26193, maskMove10), (EN.Certificate.SharedKeys.v26876, maskMove12), (EN.Certificate.SharedKeys.v30347, maskMove14), (EN.Certificate.SharedKeys.v30802, maskMove16), (EN.Certificate.SharedKeys.v24285, maskMove74), (EN.Certificate.SharedKeys.v24360, maskMove75), (EN.Certificate.SharedKeys.v26766, maskMove76), (EN.Certificate.SharedKeys.v26898, maskMove77), (EN.Certificate.SharedKeys.v26766, maskMove78), (EN.Certificate.SharedKeys.v26898, maskMove79), (EN.Certificate.SharedKeys.v30774, maskMove80), (EN.Certificate.SharedKeys.v30825, maskMove81), (EN.Certificate.SharedKeys.v31341, maskMove18), (EN.Certificate.SharedKeys.v31374, maskMove20), (EN.Certificate.SharedKeys.v31462, maskMove22), (EN.Certificate.SharedKeys.v31514, maskMove24), (EN.Certificate.SharedKeys.v31462, maskMove26), (EN.Certificate.SharedKeys.v31514, maskMove28), (EN.Certificate.SharedKeys.v31584, maskMove30), (EN.Certificate.SharedKeys.v31625, maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨758, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (360453) 16777216, #[(⟨6, 758, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7150, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39662, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39918, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44014, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48108, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44014, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48045, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48567, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48573, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05878, maskMove65), (EN.Certificate.SharedKeys.v16483, maskMove82), (EN.Certificate.SharedKeys.v17252, maskMove67), (EN.Certificate.SharedKeys.v18552, maskMove83), (EN.Certificate.SharedKeys.v19352, maskMove69), (EN.Certificate.SharedKeys.v18552, maskMove84), (EN.Certificate.SharedKeys.v19352, maskMove71), (EN.Certificate.SharedKeys.v22606, maskMove85), (EN.Certificate.SharedKeys.v23179, maskMove73), (EN.Certificate.SharedKeys.v24280, maskMove3), (EN.Certificate.SharedKeys.v24347, maskMove4), (EN.Certificate.SharedKeys.v26744, maskMove7), (EN.Certificate.SharedKeys.v26876, maskMove8), (EN.Certificate.SharedKeys.v26744, maskMove11), (EN.Certificate.SharedKeys.v26876, maskMove12), (EN.Certificate.SharedKeys.v30760, maskMove15), (EN.Certificate.SharedKeys.v30802, maskMove16), (EN.Certificate.SharedKeys.v22349, maskMove86), (EN.Certificate.SharedKeys.v24360, maskMove75), (EN.Certificate.SharedKeys.v26204, maskMove87), (EN.Certificate.SharedKeys.v26898, maskMove77), (EN.Certificate.SharedKeys.v26204, maskMove88), (EN.Certificate.SharedKeys.v26898, maskMove79), (EN.Certificate.SharedKeys.v30364, maskMove89), (EN.Certificate.SharedKeys.v30825, maskMove81), (EN.Certificate.SharedKeys.v31347, maskMove19), (EN.Certificate.SharedKeys.v31374, maskMove20), (EN.Certificate.SharedKeys.v31471, maskMove23), (EN.Certificate.SharedKeys.v31514, maskMove24), (EN.Certificate.SharedKeys.v31471, maskMove27), (EN.Certificate.SharedKeys.v31514, maskMove28), (EN.Certificate.SharedKeys.v31590, maskMove31), (EN.Certificate.SharedKeys.v31625, maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨758, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-689147) 67108864, #[(⟨6, 758, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6823, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39654, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39918, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05877, maskMove90), (EN.Certificate.SharedKeys.v17953, maskMove91), (EN.Certificate.SharedKeys.v18540, maskMove68), (EN.Certificate.SharedKeys.v18552, maskMove83), (EN.Certificate.SharedKeys.v19352, maskMove69), (EN.Certificate.SharedKeys.v22494, maskMove92), (EN.Certificate.SharedKeys.v22597, maskMove72), (EN.Certificate.SharedKeys.v22606, maskMove85), (EN.Certificate.SharedKeys.v23179, maskMove73), (EN.Certificate.SharedKeys.v26002, maskMove5), (EN.Certificate.SharedKeys.v26193, maskMove6), (EN.Certificate.SharedKeys.v26744, maskMove7), (EN.Certificate.SharedKeys.v26876, maskMove8), (EN.Certificate.SharedKeys.v30312, maskMove13), (EN.Certificate.SharedKeys.v30347, maskMove14), (EN.Certificate.SharedKeys.v30760, maskMove15), (EN.Certificate.SharedKeys.v30802, maskMove16), (EN.Certificate.SharedKeys.v26018, maskMove93), (EN.Certificate.SharedKeys.v26766, maskMove76), (EN.Certificate.SharedKeys.v26204, maskMove87), (EN.Certificate.SharedKeys.v26898, maskMove77), (EN.Certificate.SharedKeys.v30322, maskMove94), (EN.Certificate.SharedKeys.v30774, maskMove80), (EN.Certificate.SharedKeys.v30364, maskMove89), (EN.Certificate.SharedKeys.v30825, maskMove81), (EN.Certificate.SharedKeys.v31405, maskMove21), (EN.Certificate.SharedKeys.v31462, maskMove22), (EN.Certificate.SharedKeys.v31471, maskMove23), (EN.Certificate.SharedKeys.v31514, maskMove24), (EN.Certificate.SharedKeys.v31539, maskMove29), (EN.Certificate.SharedKeys.v31584, maskMove30), (EN.Certificate.SharedKeys.v31590, maskMove31), (EN.Certificate.SharedKeys.v31625, maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex2 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-689147) 67108864, #[(⟨6, 758, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6823, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39654, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39918, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨758, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-2468573) 67108864, #[(⟨6, 758, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39532, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43894, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44012, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44014, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48044, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48565, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48565, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48567, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48572, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05876, maskMove65), (EN.Certificate.SharedKeys.v21915, maskMove1), (EN.Certificate.SharedKeys.v22345, maskMove2), (EN.Certificate.SharedKeys.v24280, maskMove3), (EN.Certificate.SharedKeys.v24347, maskMove4), (EN.Certificate.SharedKeys.v26002, maskMove5), (EN.Certificate.SharedKeys.v26193, maskMove6), (EN.Certificate.SharedKeys.v26744, maskMove7), (EN.Certificate.SharedKeys.v26876, maskMove8), (EN.Certificate.SharedKeys.v26002, maskMove9), (EN.Certificate.SharedKeys.v26193, maskMove10), (EN.Certificate.SharedKeys.v26744, maskMove11), (EN.Certificate.SharedKeys.v26876, maskMove12), (EN.Certificate.SharedKeys.v30312, maskMove13), (EN.Certificate.SharedKeys.v30347, maskMove14), (EN.Certificate.SharedKeys.v30760, maskMove15), (EN.Certificate.SharedKeys.v30802, maskMove16), (EN.Certificate.SharedKeys.v31308, maskMove17), (EN.Certificate.SharedKeys.v31341, maskMove18), (EN.Certificate.SharedKeys.v31347, maskMove19), (EN.Certificate.SharedKeys.v31374, maskMove20), (EN.Certificate.SharedKeys.v31405, maskMove21), (EN.Certificate.SharedKeys.v31462, maskMove22), (EN.Certificate.SharedKeys.v31471, maskMove23), (EN.Certificate.SharedKeys.v31514, maskMove24), (EN.Certificate.SharedKeys.v31405, maskMove25), (EN.Certificate.SharedKeys.v31462, maskMove26), (EN.Certificate.SharedKeys.v31471, maskMove27), (EN.Certificate.SharedKeys.v31514, maskMove28), (EN.Certificate.SharedKeys.v31539, maskMove29), (EN.Certificate.SharedKeys.v31584, maskMove30), (EN.Certificate.SharedKeys.v31590, maskMove31), (EN.Certificate.SharedKeys.v31625, maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex4 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨758, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-1444785) 67108864, #[(⟨6, 758, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39532, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44012, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43894, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44014, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48044, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48565, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48565, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48567, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48572, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05875, maskMove65), (EN.Certificate.SharedKeys.v21919, maskMove95), (EN.Certificate.SharedKeys.v24285, maskMove74), (EN.Certificate.SharedKeys.v22349, maskMove86), (EN.Certificate.SharedKeys.v24360, maskMove75), (EN.Certificate.SharedKeys.v26018, maskMove93), (EN.Certificate.SharedKeys.v26766, maskMove76), (EN.Certificate.SharedKeys.v26204, maskMove87), (EN.Certificate.SharedKeys.v26898, maskMove77), (EN.Certificate.SharedKeys.v26018, maskMove96), (EN.Certificate.SharedKeys.v26766, maskMove78), (EN.Certificate.SharedKeys.v26204, maskMove88), (EN.Certificate.SharedKeys.v26898, maskMove79), (EN.Certificate.SharedKeys.v30322, maskMove94), (EN.Certificate.SharedKeys.v30774, maskMove80), (EN.Certificate.SharedKeys.v30364, maskMove89), (EN.Certificate.SharedKeys.v30825, maskMove81), (EN.Certificate.SharedKeys.v31308, maskMove17), (EN.Certificate.SharedKeys.v31341, maskMove18), (EN.Certificate.SharedKeys.v31347, maskMove19), (EN.Certificate.SharedKeys.v31374, maskMove20), (EN.Certificate.SharedKeys.v31405, maskMove21), (EN.Certificate.SharedKeys.v31462, maskMove22), (EN.Certificate.SharedKeys.v31471, maskMove23), (EN.Certificate.SharedKeys.v31514, maskMove24), (EN.Certificate.SharedKeys.v31405, maskMove25), (EN.Certificate.SharedKeys.v31462, maskMove26), (EN.Certificate.SharedKeys.v31471, maskMove27), (EN.Certificate.SharedKeys.v31514, maskMove28), (EN.Certificate.SharedKeys.v31539, maskMove29), (EN.Certificate.SharedKeys.v31584, maskMove30), (EN.Certificate.SharedKeys.v31590, maskMove31), (EN.Certificate.SharedKeys.v31625, maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex5 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 1), (0, 1), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-202241) 67108864, #[(⟨4, 31, 0, 0, #[0, 0, 1, 1]⟩, 1), (⟨4, 31, 0, 0, #[0, 0, 1, 2]⟩, -1), (⟨5, 187, 4, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 7, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 1, 0, 1]⟩, -2), (⟨5, 495, 0, 0, #[0, 0, 0, 1, 1]⟩, -2), (⟨5, 255, 0, 0, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 511, 0, 0, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00529, maskMove97), (EN.Certificate.SharedKeys.v02215, maskMove98), (EN.Certificate.SharedKeys.v02792, maskMove99), (EN.Certificate.SharedKeys.v02792, maskMove100), (EN.Certificate.SharedKeys.v03278, maskMove101), (EN.Certificate.SharedKeys.v03273, maskMove102), (EN.Certificate.SharedKeys.v03523, maskMove103), (EN.Certificate.SharedKeys.v03523, maskMove104), (EN.Certificate.SharedKeys.v03644, maskMove105)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-202241) 67108864, #[(⟨4, 31, 0, 0, #[0, 0, 1, 1]⟩, 1), (⟨4, 31, 0, 0, #[0, 0, 1, 2]⟩, -1), (⟨5, 187, 4, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 7, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 1, 0, 1]⟩, -2), (⟨5, 495, 0, 0, #[0, 0, 0, 1, 1]⟩, -2), (⟨5, 255, 0, 0, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 511, 0, 0, #[0, 0, 0, 1, 1]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 1), (0, 1), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-77985) 33554432, #[(⟨4, 31, 0, 0, #[0, 0, 1, 1]⟩, 1), (⟨4, 31, 0, 0, #[0, 1, 1, 1]⟩, -1), (⟨5, 63, 0, 0, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 1, 0, 1]⟩, -2), (⟨5, 495, 0, 0, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 127, 0, 0, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 255, 0, 0, #[0, 0, 0, 1, 1]⟩, -2), (⟨5, 511, 0, 0, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00533, maskMove106), (EN.Certificate.SharedKeys.v01452, maskMove107), (EN.Certificate.SharedKeys.v01754, maskMove108), (EN.Certificate.SharedKeys.v02792, maskMove99), (EN.Certificate.SharedKeys.v03278, maskMove101), (EN.Certificate.SharedKeys.v02792, maskMove109), (EN.Certificate.SharedKeys.v03278, maskMove110), (EN.Certificate.SharedKeys.v03523, maskMove103), (EN.Certificate.SharedKeys.v03644, maskMove105)]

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

end EN.Certificate.ReplayDegreeRows.Rows06400
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06416

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]⟩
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
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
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
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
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
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 3
  source := 831
  destination := 495
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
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
  source := 8811
  destination := 758
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 8827
  destination := 766
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 9067
  destination := 1781
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 4
  source := 9083
  destination := 1789
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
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
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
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
  source := 25195
  destination := 5948
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 25211
  destination := 5949
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 25451
  destination := 6010
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 25467
  destination := 6011
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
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
  source := 2683
  destination := 763
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 2939
  destination := 1783
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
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
  source := 19067
  destination := 5943
  witness := ⟨#[2, 1, 0, 5, 4, 3], #[2, 1, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 4
  source := 19323
  destination := 6007
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 3
  source := 187
  destination := 187
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 4
  source := 875
  destination := 695
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 4
  source := 2923
  destination := 955
  witness := ⟨#[2, 0, 1, 5, 3, 4], #[1, 2, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 4
  source := 17259
  destination := 1885
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 4
  source := 19307
  destination := 2013
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 4
  source := 17003
  destination := 1780
  witness := ⟨#[3, 1, 2, 4, 0, 5], #[4, 1, 2, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 4
  source := 19051
  destination := 1885
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 4
  source := 758
  destination := 758
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 2550
  destination := 2550
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 3574
  destination := 3054
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 18934
  destination := 6894
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 19958
  destination := 7150
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 133622
  destination := 6894
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 134646
  destination := 7150
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 150006
  destination := 39662
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 151030
  destination := 39918
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 526838
  destination := 39548
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 527862
  destination := 41966
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 543222
  destination := 43894
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 544246
  destination := 44014
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 657910
  destination := 43894
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 658934
  destination := 44014
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 674294
  destination := 48045
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 675318
  destination := 48109
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1051126
  destination := 41964
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1052150
  destination := 41966
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1067510
  destination := 44012
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1068534
  destination := 44014
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1182198
  destination := 44012
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1183222
  destination := 44014
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 1198582
  destination := 48108
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 1199606
  destination := 48109
  witness := ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 1575414
  destination := 48561
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 1576438
  destination := 48563
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 1591798
  destination := 48565
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 1592822
  destination := 48567
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1706486
  destination := 48565
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1707510
  destination := 48567
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1722870
  destination := 48573
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1723894
  destination := 48575
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 758
  destination := 758
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 18902
  destination := 6823
  witness := ⟨#[1, 2, 0, 3, 4, 5, 6], #[2, 0, 1, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 19926
  destination := 6894
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 149974
  destination := 39654
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 150998
  destination := 39662
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 543190
  destination := 43889
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 544214
  destination := 44012
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 674262
  destination := 48044
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 675286
  destination := 48108
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 1067478
  destination := 43889
  witness := ⟨#[2, 0, 1, 5, 6, 3, 4], #[1, 2, 0, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 1068502
  destination := 43894
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1198550
  destination := 48044
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 1199574
  destination := 48045
  witness := ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1591766
  destination := 48564
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1592790
  destination := 48565
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 1722838
  destination := 48572
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 1723862
  destination := 48573
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 526806
  destination := 39532
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 527830
  destination := 41964
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 657878
  destination := 43889
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 658902
  destination := 44012
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 1575382
  destination := 48560
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 1576406
  destination := 48561
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 1706454
  destination := 48564
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 1707478
  destination := 48565
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 3
  source := 191
  destination := 191
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 3
  source := 255
  destination := 255
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 3
  source := 447
  destination := 255
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 3
  source := 511
  destination := 511
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 3
  source := 703
  destination := 255
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 3
  source := 767
  destination := 511
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 3
  source := 959
  destination := 511
  witness := ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 3
  source := 1023
  destination := 1023
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 3
  source := 439
  destination := 191
  witness := ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 3
  source := 503
  destination := 255
  witness := ⟨#[2, 0, 1, 3, 4], #[1, 2, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 3
  source := 951
  destination := 255
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 3
  source := 1015
  destination := 511
  witness := ⟨#[3, 0, 1, 2, 4], #[1, 2, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 1), (0, 1), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-77985) 33554432, #[(⟨4, 31, 0, 0, #[0, 0, 1, 1]⟩, 1), (⟨4, 31, 0, 0, #[0, 1, 1, 1]⟩, -1), (⟨5, 63, 0, 0, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 1, 0, 1]⟩, -2), (⟨5, 495, 0, 0, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 127, 0, 0, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 255, 0, 0, #[0, 0, 0, 1, 1]⟩, -2), (⟨5, 511, 0, 0, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00533, maskMove0), (EN.Certificate.SharedKeys.v01452, maskMove1), (EN.Certificate.SharedKeys.v01754, maskMove2), (EN.Certificate.SharedKeys.v02792, maskMove3), (EN.Certificate.SharedKeys.v03278, maskMove4), (EN.Certificate.SharedKeys.v02792, maskMove5), (EN.Certificate.SharedKeys.v03278, maskMove6), (EN.Certificate.SharedKeys.v03523, maskMove7), (EN.Certificate.SharedKeys.v03644, maskMove8)]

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
  replayPatternAt 3 ⟨187, (1, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-594947) 67108864, #[(⟨5, 187, 4, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 4, 4, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 758, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1789, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 5875, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6011, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6014, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02207, maskMove9), (EN.Certificate.SharedKeys.v05883, maskMove10), (EN.Certificate.SharedKeys.v06809, maskMove11), (EN.Certificate.SharedKeys.v08842, maskMove12), (EN.Certificate.SharedKeys.v09322, maskMove13), (EN.Certificate.SharedKeys.v08842, maskMove14), (EN.Certificate.SharedKeys.v09322, maskMove15), (EN.Certificate.SharedKeys.v12086, maskMove16), (EN.Certificate.SharedKeys.v12200, maskMove17), (EN.Certificate.SharedKeys.v12829, maskMove18), (EN.Certificate.SharedKeys.v13027, maskMove19), (EN.Certificate.SharedKeys.v13601, maskMove20), (EN.Certificate.SharedKeys.v13804, maskMove21), (EN.Certificate.SharedKeys.v13601, maskMove22), (EN.Certificate.SharedKeys.v13804, maskMove23), (EN.Certificate.SharedKeys.v14027, maskMove24), (EN.Certificate.SharedKeys.v14303, maskMove25)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨187, (1, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (4483) 67108864, #[(⟨5, 187, 4, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 4, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 635, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 766, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1789, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1783, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5911, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6011, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6007, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02215, maskMove9), (EN.Certificate.SharedKeys.v04622, maskMove26), (EN.Certificate.SharedKeys.v06588, maskMove27), (EN.Certificate.SharedKeys.v06588, maskMove28), (EN.Certificate.SharedKeys.v09030, maskMove29), (EN.Certificate.SharedKeys.v06809, maskMove11), (EN.Certificate.SharedKeys.v09322, maskMove13), (EN.Certificate.SharedKeys.v09322, maskMove15), (EN.Certificate.SharedKeys.v12200, maskMove17), (EN.Certificate.SharedKeys.v12425, maskMove30), (EN.Certificate.SharedKeys.v12587, maskMove31), (EN.Certificate.SharedKeys.v12587, maskMove32), (EN.Certificate.SharedKeys.v13390, maskMove33), (EN.Certificate.SharedKeys.v13027, maskMove19), (EN.Certificate.SharedKeys.v13804, maskMove21), (EN.Certificate.SharedKeys.v13804, maskMove23), (EN.Certificate.SharedKeys.v14303, maskMove25)]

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
  replayPatternAt 3 ⟨187, (1, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (75375) 33554432, #[(⟨5, 187, 4, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 4, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 695, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6007, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02210, maskMove34), (EN.Certificate.SharedKeys.v05265, maskMove35), (EN.Certificate.SharedKeys.v06588, maskMove27), (EN.Certificate.SharedKeys.v07475, maskMove36), (EN.Certificate.SharedKeys.v09030, maskMove29), (EN.Certificate.SharedKeys.v08842, maskMove12), (EN.Certificate.SharedKeys.v09322, maskMove13), (EN.Certificate.SharedKeys.v12086, maskMove16), (EN.Certificate.SharedKeys.v12200, maskMove17), (EN.Certificate.SharedKeys.v09800, maskMove37), (EN.Certificate.SharedKeys.v12587, maskMove31), (EN.Certificate.SharedKeys.v10972, maskMove38), (EN.Certificate.SharedKeys.v13390, maskMove33), (EN.Certificate.SharedKeys.v13601, maskMove20), (EN.Certificate.SharedKeys.v13804, maskMove21), (EN.Certificate.SharedKeys.v14027, maskMove24), (EN.Certificate.SharedKeys.v14303, maskMove25)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (75375) 33554432, #[(⟨5, 187, 4, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 4, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 695, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6007, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨187, (1, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-90531) 16777216, #[(⟨5, 187, 4, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 4, 4, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1780, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6010, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5943, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 6011, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 2013, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6007, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02206, maskMove9), (EN.Certificate.SharedKeys.v08598, maskMove39), (EN.Certificate.SharedKeys.v12425, maskMove30), (EN.Certificate.SharedKeys.v09800, maskMove37), (EN.Certificate.SharedKeys.v12587, maskMove31), (EN.Certificate.SharedKeys.v09800, maskMove40), (EN.Certificate.SharedKeys.v12587, maskMove32), (EN.Certificate.SharedKeys.v10972, maskMove38), (EN.Certificate.SharedKeys.v13390, maskMove33), (EN.Certificate.SharedKeys.v12829, maskMove18), (EN.Certificate.SharedKeys.v13027, maskMove19), (EN.Certificate.SharedKeys.v13601, maskMove20), (EN.Certificate.SharedKeys.v13804, maskMove21), (EN.Certificate.SharedKeys.v13601, maskMove22), (EN.Certificate.SharedKeys.v13804, maskMove23), (EN.Certificate.SharedKeys.v14027, maskMove24), (EN.Certificate.SharedKeys.v14303, maskMove25)]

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
  replayPatternAt 4 ⟨758, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (19027) 33554432, #[(⟨6, 758, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7150, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39662, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39918, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43894, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44014, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48045, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 41964, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48108, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48567, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48573, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05883, maskMove41), (EN.Certificate.SharedKeys.v16484, maskMove42), (EN.Certificate.SharedKeys.v17253, maskMove43), (EN.Certificate.SharedKeys.v18554, maskMove44), (EN.Certificate.SharedKeys.v19353, maskMove45), (EN.Certificate.SharedKeys.v18554, maskMove46), (EN.Certificate.SharedKeys.v19353, maskMove47), (EN.Certificate.SharedKeys.v22608, maskMove48), (EN.Certificate.SharedKeys.v23180, maskMove49), (EN.Certificate.SharedKeys.v22356, maskMove50), (EN.Certificate.SharedKeys.v24363, maskMove51), (EN.Certificate.SharedKeys.v26213, maskMove52), (EN.Certificate.SharedKeys.v26904, maskMove53), (EN.Certificate.SharedKeys.v26213, maskMove54), (EN.Certificate.SharedKeys.v26904, maskMove55), (EN.Certificate.SharedKeys.v30365, maskMove56), (EN.Certificate.SharedKeys.v30826, maskMove57), (EN.Certificate.SharedKeys.v24292, maskMove58), (EN.Certificate.SharedKeys.v24363, maskMove59), (EN.Certificate.SharedKeys.v26772, maskMove60), (EN.Certificate.SharedKeys.v26904, maskMove61), (EN.Certificate.SharedKeys.v26772, maskMove62), (EN.Certificate.SharedKeys.v26904, maskMove63), (EN.Certificate.SharedKeys.v30775, maskMove64), (EN.Certificate.SharedKeys.v30826, maskMove65), (EN.Certificate.SharedKeys.v31348, maskMove66), (EN.Certificate.SharedKeys.v31375, maskMove67), (EN.Certificate.SharedKeys.v31472, maskMove68), (EN.Certificate.SharedKeys.v31515, maskMove69), (EN.Certificate.SharedKeys.v31472, maskMove70), (EN.Certificate.SharedKeys.v31515, maskMove71), (EN.Certificate.SharedKeys.v31591, maskMove72), (EN.Certificate.SharedKeys.v31626, maskMove73)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨758, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (19027) 33554432, #[(⟨6, 758, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7150, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39662, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39918, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44012, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44014, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48108, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39548, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48045, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48567, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48573, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05883, maskMove41), (EN.Certificate.SharedKeys.v16484, maskMove42), (EN.Certificate.SharedKeys.v17253, maskMove43), (EN.Certificate.SharedKeys.v18554, maskMove44), (EN.Certificate.SharedKeys.v19353, maskMove45), (EN.Certificate.SharedKeys.v18554, maskMove46), (EN.Certificate.SharedKeys.v19353, maskMove47), (EN.Certificate.SharedKeys.v22608, maskMove48), (EN.Certificate.SharedKeys.v23180, maskMove49), (EN.Certificate.SharedKeys.v22356, maskMove50), (EN.Certificate.SharedKeys.v24363, maskMove51), (EN.Certificate.SharedKeys.v26213, maskMove52), (EN.Certificate.SharedKeys.v26904, maskMove53), (EN.Certificate.SharedKeys.v26213, maskMove54), (EN.Certificate.SharedKeys.v26904, maskMove55), (EN.Certificate.SharedKeys.v30365, maskMove56), (EN.Certificate.SharedKeys.v30826, maskMove57), (EN.Certificate.SharedKeys.v24292, maskMove58), (EN.Certificate.SharedKeys.v24363, maskMove59), (EN.Certificate.SharedKeys.v26772, maskMove60), (EN.Certificate.SharedKeys.v26904, maskMove61), (EN.Certificate.SharedKeys.v26772, maskMove62), (EN.Certificate.SharedKeys.v26904, maskMove63), (EN.Certificate.SharedKeys.v30775, maskMove64), (EN.Certificate.SharedKeys.v30826, maskMove65), (EN.Certificate.SharedKeys.v31348, maskMove66), (EN.Certificate.SharedKeys.v31375, maskMove67), (EN.Certificate.SharedKeys.v31472, maskMove68), (EN.Certificate.SharedKeys.v31515, maskMove69), (EN.Certificate.SharedKeys.v31472, maskMove70), (EN.Certificate.SharedKeys.v31515, maskMove71), (EN.Certificate.SharedKeys.v31591, maskMove72), (EN.Certificate.SharedKeys.v31626, maskMove73)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨758, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-114977) 33554432, #[(⟨6, 758, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6823, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7150, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39654, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39918, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43894, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44012, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44014, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48044, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48045, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48108, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48109, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48564, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48567, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48575, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05882, maskMove74), (EN.Certificate.SharedKeys.v17950, maskMove75), (EN.Certificate.SharedKeys.v18554, maskMove44), (EN.Certificate.SharedKeys.v18554, maskMove76), (EN.Certificate.SharedKeys.v19353, maskMove45), (EN.Certificate.SharedKeys.v22496, maskMove77), (EN.Certificate.SharedKeys.v22608, maskMove48), (EN.Certificate.SharedKeys.v22608, maskMove78), (EN.Certificate.SharedKeys.v23180, maskMove49), (EN.Certificate.SharedKeys.v26017, maskMove79), (EN.Certificate.SharedKeys.v26213, maskMove52), (EN.Certificate.SharedKeys.v26772, maskMove80), (EN.Certificate.SharedKeys.v26904, maskMove53), (EN.Certificate.SharedKeys.v30323, maskMove81), (EN.Certificate.SharedKeys.v30365, maskMove56), (EN.Certificate.SharedKeys.v30775, maskMove82), (EN.Certificate.SharedKeys.v30826, maskMove57), (EN.Certificate.SharedKeys.v26017, maskMove83), (EN.Certificate.SharedKeys.v26772, maskMove60), (EN.Certificate.SharedKeys.v26213, maskMove84), (EN.Certificate.SharedKeys.v26904, maskMove61), (EN.Certificate.SharedKeys.v30323, maskMove85), (EN.Certificate.SharedKeys.v30775, maskMove64), (EN.Certificate.SharedKeys.v30365, maskMove86), (EN.Certificate.SharedKeys.v30826, maskMove65), (EN.Certificate.SharedKeys.v31406, maskMove87), (EN.Certificate.SharedKeys.v31472, maskMove68), (EN.Certificate.SharedKeys.v31472, maskMove88), (EN.Certificate.SharedKeys.v31515, maskMove69), (EN.Certificate.SharedKeys.v31540, maskMove89), (EN.Certificate.SharedKeys.v31591, maskMove72), (EN.Certificate.SharedKeys.v31591, maskMove90), (EN.Certificate.SharedKeys.v31626, maskMove73)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex2 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-114977) 33554432, #[(⟨6, 758, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6823, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7150, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39654, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39918, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43894, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44012, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44014, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48044, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48045, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48108, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48109, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48564, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48567, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48575, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨758, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-191641) 67108864, #[(⟨6, 758, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39532, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43894, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44012, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44014, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48044, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48563, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48565, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48567, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48572, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48575, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05881, maskMove41), (EN.Certificate.SharedKeys.v21926, maskMove91), (EN.Certificate.SharedKeys.v22356, maskMove50), (EN.Certificate.SharedKeys.v24292, maskMove92), (EN.Certificate.SharedKeys.v24363, maskMove51), (EN.Certificate.SharedKeys.v26017, maskMove79), (EN.Certificate.SharedKeys.v26213, maskMove52), (EN.Certificate.SharedKeys.v26772, maskMove80), (EN.Certificate.SharedKeys.v26904, maskMove53), (EN.Certificate.SharedKeys.v26017, maskMove93), (EN.Certificate.SharedKeys.v26213, maskMove54), (EN.Certificate.SharedKeys.v26772, maskMove94), (EN.Certificate.SharedKeys.v26904, maskMove55), (EN.Certificate.SharedKeys.v30323, maskMove81), (EN.Certificate.SharedKeys.v30365, maskMove56), (EN.Certificate.SharedKeys.v30775, maskMove82), (EN.Certificate.SharedKeys.v30826, maskMove57), (EN.Certificate.SharedKeys.v31309, maskMove95), (EN.Certificate.SharedKeys.v31348, maskMove66), (EN.Certificate.SharedKeys.v31348, maskMove96), (EN.Certificate.SharedKeys.v31375, maskMove67), (EN.Certificate.SharedKeys.v31406, maskMove87), (EN.Certificate.SharedKeys.v31472, maskMove68), (EN.Certificate.SharedKeys.v31472, maskMove88), (EN.Certificate.SharedKeys.v31515, maskMove69), (EN.Certificate.SharedKeys.v31406, maskMove97), (EN.Certificate.SharedKeys.v31472, maskMove70), (EN.Certificate.SharedKeys.v31472, maskMove98), (EN.Certificate.SharedKeys.v31515, maskMove71), (EN.Certificate.SharedKeys.v31540, maskMove89), (EN.Certificate.SharedKeys.v31591, maskMove72), (EN.Certificate.SharedKeys.v31591, maskMove90), (EN.Certificate.SharedKeys.v31626, maskMove73)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex4 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨758, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-191641) 67108864, #[(⟨6, 758, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39532, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44012, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43894, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44014, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48044, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48563, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48565, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48567, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48572, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48575, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05881, maskMove41), (EN.Certificate.SharedKeys.v21926, maskMove91), (EN.Certificate.SharedKeys.v22356, maskMove50), (EN.Certificate.SharedKeys.v24292, maskMove92), (EN.Certificate.SharedKeys.v24363, maskMove51), (EN.Certificate.SharedKeys.v26017, maskMove79), (EN.Certificate.SharedKeys.v26213, maskMove52), (EN.Certificate.SharedKeys.v26772, maskMove80), (EN.Certificate.SharedKeys.v26904, maskMove53), (EN.Certificate.SharedKeys.v26017, maskMove93), (EN.Certificate.SharedKeys.v26213, maskMove54), (EN.Certificate.SharedKeys.v26772, maskMove94), (EN.Certificate.SharedKeys.v26904, maskMove55), (EN.Certificate.SharedKeys.v30323, maskMove81), (EN.Certificate.SharedKeys.v30365, maskMove56), (EN.Certificate.SharedKeys.v30775, maskMove82), (EN.Certificate.SharedKeys.v30826, maskMove57), (EN.Certificate.SharedKeys.v31309, maskMove95), (EN.Certificate.SharedKeys.v31348, maskMove66), (EN.Certificate.SharedKeys.v31348, maskMove96), (EN.Certificate.SharedKeys.v31375, maskMove67), (EN.Certificate.SharedKeys.v31406, maskMove87), (EN.Certificate.SharedKeys.v31472, maskMove68), (EN.Certificate.SharedKeys.v31472, maskMove88), (EN.Certificate.SharedKeys.v31515, maskMove69), (EN.Certificate.SharedKeys.v31406, maskMove97), (EN.Certificate.SharedKeys.v31472, maskMove70), (EN.Certificate.SharedKeys.v31472, maskMove98), (EN.Certificate.SharedKeys.v31515, maskMove71), (EN.Certificate.SharedKeys.v31540, maskMove89), (EN.Certificate.SharedKeys.v31591, maskMove72), (EN.Certificate.SharedKeys.v31591, maskMove90), (EN.Certificate.SharedKeys.v31626, maskMove73)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex4 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 2 ⟨63, (0, 1), (0, 1), #[1, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-116941) 4194304, #[(⟨4, 63, 0, 0, #[1, 1, 0, 0]⟩, 1), (⟨4, 63, 0, 0, #[1, 2, 0, 0]⟩, -1), (⟨5, 191, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[1, 0, 1, 0, 0]⟩, -2), (⟨5, 511, 0, 0, #[1, 1, 0, 0, 0]⟩, -2), (⟨5, 511, 2, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 1023, 0, 0, #[1, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00692, maskMove99), (EN.Certificate.SharedKeys.v02290, maskMove100), (EN.Certificate.SharedKeys.v03285, maskMove101), (EN.Certificate.SharedKeys.v03353, maskMove102), (EN.Certificate.SharedKeys.v03652, maskMove103), (EN.Certificate.SharedKeys.v03353, maskMove104), (EN.Certificate.SharedKeys.v03652, maskMove105), (EN.Certificate.SharedKeys.v03715, maskMove106), (EN.Certificate.SharedKeys.v03766, maskMove107)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-116941) 4194304, #[(⟨4, 63, 0, 0, #[1, 1, 0, 0]⟩, 1), (⟨4, 63, 0, 0, #[1, 2, 0, 0]⟩, -1), (⟨5, 191, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[1, 0, 1, 0, 0]⟩, -2), (⟨5, 511, 0, 0, #[1, 1, 0, 0, 0]⟩, -2), (⟨5, 511, 2, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 1023, 0, 0, #[1, 1, 0, 0, 0]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  replayPatternAt 2 ⟨63, (0, 1), (0, 1), #[1, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-440067) 67108864, #[(⟨4, 63, 0, 0, #[1, 1, 0, 0]⟩, 1), (⟨4, 63, 0, 0, #[1, 1, 0, 1]⟩, -1), (⟨5, 191, 4, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[1, 0, 1, 0, 0]⟩, -2), (⟨5, 511, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 7, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 511, 2, 2, #[1, 0, 0, 1, 0]⟩, -2), (⟨5, 1023, 0, 0, #[1, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00691, maskMove108), (EN.Certificate.SharedKeys.v02398, maskMove109), (EN.Certificate.SharedKeys.v03353, maskMove102), (EN.Certificate.SharedKeys.v03353, maskMove110), (EN.Certificate.SharedKeys.v03652, maskMove103), (EN.Certificate.SharedKeys.v03514, maskMove111), (EN.Certificate.SharedKeys.v03715, maskMove106), (EN.Certificate.SharedKeys.v03715, maskMove112), (EN.Certificate.SharedKeys.v03766, maskMove107)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-440067) 67108864, #[(⟨4, 63, 0, 0, #[1, 1, 0, 0]⟩, 1), (⟨4, 63, 0, 0, #[1, 1, 0, 1]⟩, -1), (⟨5, 191, 4, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[1, 0, 1, 0, 0]⟩, -2), (⟨5, 511, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 7, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 511, 2, 2, #[1, 0, 0, 1, 0]⟩, -2), (⟨5, 1023, 0, 0, #[1, 1, 0, 0, 0]⟩, -1)]⟩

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

end EN.Certificate.ReplayDegreeRows.Rows06416
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06432

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 3
  source := 191
  destination := 191
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 4
  source := 879
  destination := 759
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 895
  destination := 767
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 4
  source := 2927
  destination := 1783
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 4
  source := 2943
  destination := 1791
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 4
  source := 9071
  destination := 1783
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 9087
  destination := 1791
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 4
  source := 11119
  destination := 5879
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 4
  source := 11135
  destination := 5887
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 4
  source := 17263
  destination := 5950
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 17279
  destination := 5951
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 19311
  destination := 6014
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 19327
  destination := 6015
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 4
  source := 25455
  destination := 6014
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 25471
  destination := 6015
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 4
  source := 27503
  destination := 6142
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 27519
  destination := 6143
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 4
  source := 639
  destination := 639
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 2687
  destination := 767
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 8831
  destination := 767
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 10879
  destination := 1791
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 17023
  destination := 5919
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 19071
  destination := 5951
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 25215
  destination := 5951
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 27263
  destination := 6015
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 3
  source := 191
  destination := 191
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 2671
  destination := 759
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 10863
  destination := 1783
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 19055
  destination := 5950
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 27247
  destination := 6014
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 17007
  destination := 5873
  witness := ⟨#[1, 2, 3, 4, 0, 5], #[4, 0, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 4
  source := 25199
  destination := 5950
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 4
  source := 759
  destination := 759
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 2551
  destination := 2551
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 3575
  destination := 3055
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 18935
  destination := 6895
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 19959
  destination := 7151
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 133623
  destination := 6895
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 134647
  destination := 7151
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 150007
  destination := 39663
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 151031
  destination := 39919
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 526839
  destination := 39550
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 527863
  destination := 41967
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 543223
  destination := 43895
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 544247
  destination := 44015
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 657911
  destination := 43895
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 658935
  destination := 44015
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 674295
  destination := 48047
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 675319
  destination := 48111
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1051127
  destination := 41965
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1052151
  destination := 41967
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1067511
  destination := 44013
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1068535
  destination := 44015
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1182199
  destination := 44013
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1183223
  destination := 44015
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1198583
  destination := 48109
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1199607
  destination := 48111
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1575415
  destination := 48625
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1576439
  destination := 48627
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1591799
  destination := 48629
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1592823
  destination := 48631
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1706487
  destination := 48629
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1707511
  destination := 48631
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1722871
  destination := 48637
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 1723895
  destination := 48639
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 759
  destination := 759
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 18903
  destination := 6887
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 19927
  destination := 6895
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 149975
  destination := 39655
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 150999
  destination := 39663
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 543191
  destination := 43891
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 544215
  destination := 44013
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 674263
  destination := 48045
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 675287
  destination := 48109
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1067479
  destination := 43891
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1068503
  destination := 43895
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1198551
  destination := 48045
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1199575
  destination := 48047
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1591767
  destination := 48628
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1592791
  destination := 48629
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1722839
  destination := 48636
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 1723863
  destination := 48637
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 526807
  destination := 39534
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 527831
  destination := 41965
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 657879
  destination := 43891
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 658903
  destination := 44013
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 1575383
  destination := 48624
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1576407
  destination := 48625
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1706455
  destination := 48628
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 1707479
  destination := 48629
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 3
  source := 255
  destination := 255
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 3
  source := 447
  destination := 255
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 3
  source := 511
  destination := 511
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 3
  source := 703
  destination := 255
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 3
  source := 767
  destination := 511
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 3
  source := 959
  destination := 511
  witness := ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 3
  source := 1023
  destination := 1023
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 3
  source := 439
  destination := 191
  witness := ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 3
  source := 503
  destination := 255
  witness := ⟨#[2, 0, 1, 3, 4], #[1, 2, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 3
  source := 951
  destination := 255
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 3
  source := 1015
  destination := 511
  witness := ⟨#[3, 0, 1, 2, 4], #[1, 2, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 3
  source := 247
  destination := 191
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 3
  source := 759
  destination := 255
  witness := ⟨#[2, 0, 3, 1, 4], #[1, 3, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 3
  source := 695
  destination := 191
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 4
  source := 879
  destination := 759
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 4
  source := 17263
  destination := 5950
  witness := ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-995127) 67108864, #[(⟨5, 191, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 759, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1791, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 5879, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 6015, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 6142, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02286, maskMove0), (EN.Certificate.SharedKeys.v05887, maskMove1), (EN.Certificate.SharedKeys.v06815, maskMove2), (EN.Certificate.SharedKeys.v08913, maskMove3), (EN.Certificate.SharedKeys.v09362, maskMove4), (EN.Certificate.SharedKeys.v08913, maskMove5), (EN.Certificate.SharedKeys.v09362, maskMove6), (EN.Certificate.SharedKeys.v12141, maskMove7), (EN.Certificate.SharedKeys.v12238, maskMove8), (EN.Certificate.SharedKeys.v13033, maskMove9), (EN.Certificate.SharedKeys.v13192, maskMove10), (EN.Certificate.SharedKeys.v13830, maskMove11), (EN.Certificate.SharedKeys.v14106, maskMove12), (EN.Certificate.SharedKeys.v13830, maskMove13), (EN.Certificate.SharedKeys.v14106, maskMove14), (EN.Certificate.SharedKeys.v14330, maskMove15), (EN.Certificate.SharedKeys.v14422, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-986537) 67108864, #[(⟨5, 191, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1791, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1791, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5887, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6015, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 6015, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02290, maskMove0), (EN.Certificate.SharedKeys.v04645, maskMove17), (EN.Certificate.SharedKeys.v06815, maskMove2), (EN.Certificate.SharedKeys.v06859, maskMove18), (EN.Certificate.SharedKeys.v09362, maskMove4), (EN.Certificate.SharedKeys.v06859, maskMove19), (EN.Certificate.SharedKeys.v09362, maskMove6), (EN.Certificate.SharedKeys.v09405, maskMove20), (EN.Certificate.SharedKeys.v12238, maskMove8), (EN.Certificate.SharedKeys.v12474, maskMove21), (EN.Certificate.SharedKeys.v13192, maskMove10), (EN.Certificate.SharedKeys.v13236, maskMove22), (EN.Certificate.SharedKeys.v14106, maskMove12), (EN.Certificate.SharedKeys.v13236, maskMove23), (EN.Certificate.SharedKeys.v14106, maskMove14), (EN.Certificate.SharedKeys.v14173, maskMove24), (EN.Certificate.SharedKeys.v14422, maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-502191) 67108864, #[(⟨5, 191, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 0, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 759, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5887, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02285, maskMove25), (EN.Certificate.SharedKeys.v05909, maskMove26), (EN.Certificate.SharedKeys.v06859, maskMove18), (EN.Certificate.SharedKeys.v08913, maskMove3), (EN.Certificate.SharedKeys.v09362, maskMove4), (EN.Certificate.SharedKeys.v08973, maskMove27), (EN.Certificate.SharedKeys.v09405, maskMove20), (EN.Certificate.SharedKeys.v12141, maskMove7), (EN.Certificate.SharedKeys.v12238, maskMove8), (EN.Certificate.SharedKeys.v13058, maskMove28), (EN.Certificate.SharedKeys.v13236, maskMove22), (EN.Certificate.SharedKeys.v13830, maskMove11), (EN.Certificate.SharedKeys.v14106, maskMove12), (EN.Certificate.SharedKeys.v13897, maskMove29), (EN.Certificate.SharedKeys.v14173, maskMove24), (EN.Certificate.SharedKeys.v14330, maskMove15), (EN.Certificate.SharedKeys.v14422, maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-502191) 67108864, #[(⟨5, 191, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 0, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 759, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5887, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-992457) 67108864, #[(⟨5, 191, 0, 0, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 5873, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6014, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 5951, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6015, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 6014, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02284, maskMove0), (EN.Certificate.SharedKeys.v11985, maskMove30), (EN.Certificate.SharedKeys.v12474, maskMove21), (EN.Certificate.SharedKeys.v13033, maskMove9), (EN.Certificate.SharedKeys.v13192, maskMove10), (EN.Certificate.SharedKeys.v13058, maskMove28), (EN.Certificate.SharedKeys.v13236, maskMove22), (EN.Certificate.SharedKeys.v13830, maskMove11), (EN.Certificate.SharedKeys.v14106, maskMove12), (EN.Certificate.SharedKeys.v13058, maskMove31), (EN.Certificate.SharedKeys.v13236, maskMove23), (EN.Certificate.SharedKeys.v13830, maskMove13), (EN.Certificate.SharedKeys.v14106, maskMove14), (EN.Certificate.SharedKeys.v13897, maskMove29), (EN.Certificate.SharedKeys.v14173, maskMove24), (EN.Certificate.SharedKeys.v14330, maskMove15), (EN.Certificate.SharedKeys.v14422, maskMove16)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨759, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-245819) 33554432, #[(⟨6, 759, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7151, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39663, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39919, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43895, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48047, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 41965, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48109, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48631, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48637, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05887, maskMove32), (EN.Certificate.SharedKeys.v16485, maskMove33), (EN.Certificate.SharedKeys.v17254, maskMove34), (EN.Certificate.SharedKeys.v18557, maskMove35), (EN.Certificate.SharedKeys.v19355, maskMove36), (EN.Certificate.SharedKeys.v18557, maskMove37), (EN.Certificate.SharedKeys.v19355, maskMove38), (EN.Certificate.SharedKeys.v22612, maskMove39), (EN.Certificate.SharedKeys.v23182, maskMove40), (EN.Certificate.SharedKeys.v22396, maskMove41), (EN.Certificate.SharedKeys.v24364, maskMove42), (EN.Certificate.SharedKeys.v26216, maskMove43), (EN.Certificate.SharedKeys.v26905, maskMove44), (EN.Certificate.SharedKeys.v26216, maskMove45), (EN.Certificate.SharedKeys.v26905, maskMove46), (EN.Certificate.SharedKeys.v30366, maskMove47), (EN.Certificate.SharedKeys.v30827, maskMove48), (EN.Certificate.SharedKeys.v24293, maskMove49), (EN.Certificate.SharedKeys.v24364, maskMove50), (EN.Certificate.SharedKeys.v26773, maskMove51), (EN.Certificate.SharedKeys.v26905, maskMove52), (EN.Certificate.SharedKeys.v26773, maskMove53), (EN.Certificate.SharedKeys.v26905, maskMove54), (EN.Certificate.SharedKeys.v30776, maskMove55), (EN.Certificate.SharedKeys.v30827, maskMove56), (EN.Certificate.SharedKeys.v31674, maskMove57), (EN.Certificate.SharedKeys.v31716, maskMove58), (EN.Certificate.SharedKeys.v31811, maskMove59), (EN.Certificate.SharedKeys.v31877, maskMove60), (EN.Certificate.SharedKeys.v31811, maskMove61), (EN.Certificate.SharedKeys.v31877, maskMove62), (EN.Certificate.SharedKeys.v31966, maskMove63), (EN.Certificate.SharedKeys.v32017, maskMove64)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨759, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-245819) 33554432, #[(⟨6, 759, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7151, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39663, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39919, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48109, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39550, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48047, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48631, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48637, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05887, maskMove32), (EN.Certificate.SharedKeys.v16485, maskMove33), (EN.Certificate.SharedKeys.v17254, maskMove34), (EN.Certificate.SharedKeys.v18557, maskMove35), (EN.Certificate.SharedKeys.v19355, maskMove36), (EN.Certificate.SharedKeys.v18557, maskMove37), (EN.Certificate.SharedKeys.v19355, maskMove38), (EN.Certificate.SharedKeys.v22612, maskMove39), (EN.Certificate.SharedKeys.v23182, maskMove40), (EN.Certificate.SharedKeys.v22396, maskMove41), (EN.Certificate.SharedKeys.v24364, maskMove42), (EN.Certificate.SharedKeys.v26216, maskMove43), (EN.Certificate.SharedKeys.v26905, maskMove44), (EN.Certificate.SharedKeys.v26216, maskMove45), (EN.Certificate.SharedKeys.v26905, maskMove46), (EN.Certificate.SharedKeys.v30366, maskMove47), (EN.Certificate.SharedKeys.v30827, maskMove48), (EN.Certificate.SharedKeys.v24293, maskMove49), (EN.Certificate.SharedKeys.v24364, maskMove50), (EN.Certificate.SharedKeys.v26773, maskMove51), (EN.Certificate.SharedKeys.v26905, maskMove52), (EN.Certificate.SharedKeys.v26773, maskMove53), (EN.Certificate.SharedKeys.v26905, maskMove54), (EN.Certificate.SharedKeys.v30776, maskMove55), (EN.Certificate.SharedKeys.v30827, maskMove56), (EN.Certificate.SharedKeys.v31674, maskMove57), (EN.Certificate.SharedKeys.v31716, maskMove58), (EN.Certificate.SharedKeys.v31811, maskMove59), (EN.Certificate.SharedKeys.v31877, maskMove60), (EN.Certificate.SharedKeys.v31811, maskMove61), (EN.Certificate.SharedKeys.v31877, maskMove62), (EN.Certificate.SharedKeys.v31966, maskMove63), (EN.Certificate.SharedKeys.v32017, maskMove64)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨759, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-33847) 67108864, #[(⟨6, 759, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6887, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7151, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39919, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43895, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48045, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48047, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48109, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48628, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48631, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48639, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05886, maskMove65), (EN.Certificate.SharedKeys.v18374, maskMove66), (EN.Certificate.SharedKeys.v18557, maskMove35), (EN.Certificate.SharedKeys.v18557, maskMove67), (EN.Certificate.SharedKeys.v19355, maskMove36), (EN.Certificate.SharedKeys.v22500, maskMove68), (EN.Certificate.SharedKeys.v22612, maskMove39), (EN.Certificate.SharedKeys.v22612, maskMove69), (EN.Certificate.SharedKeys.v23182, maskMove40), (EN.Certificate.SharedKeys.v26027, maskMove70), (EN.Certificate.SharedKeys.v26216, maskMove43), (EN.Certificate.SharedKeys.v26773, maskMove71), (EN.Certificate.SharedKeys.v26905, maskMove44), (EN.Certificate.SharedKeys.v30324, maskMove72), (EN.Certificate.SharedKeys.v30366, maskMove47), (EN.Certificate.SharedKeys.v30776, maskMove73), (EN.Certificate.SharedKeys.v30827, maskMove48), (EN.Certificate.SharedKeys.v26027, maskMove74), (EN.Certificate.SharedKeys.v26773, maskMove51), (EN.Certificate.SharedKeys.v26216, maskMove75), (EN.Certificate.SharedKeys.v26905, maskMove52), (EN.Certificate.SharedKeys.v30324, maskMove76), (EN.Certificate.SharedKeys.v30776, maskMove55), (EN.Certificate.SharedKeys.v30366, maskMove77), (EN.Certificate.SharedKeys.v30827, maskMove56), (EN.Certificate.SharedKeys.v31748, maskMove78), (EN.Certificate.SharedKeys.v31811, maskMove59), (EN.Certificate.SharedKeys.v31811, maskMove79), (EN.Certificate.SharedKeys.v31877, maskMove60), (EN.Certificate.SharedKeys.v31914, maskMove80), (EN.Certificate.SharedKeys.v31966, maskMove63), (EN.Certificate.SharedKeys.v31966, maskMove81), (EN.Certificate.SharedKeys.v32017, maskMove64)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex2 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-33847) 67108864, #[(⟨6, 759, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6887, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7151, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39919, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43895, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48045, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48047, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48109, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48628, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48631, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48639, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨759, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-228087) 67108864, #[(⟨6, 759, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39534, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43895, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48045, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48627, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48629, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48631, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48636, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48639, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05885, maskMove32), (EN.Certificate.SharedKeys.v21958, maskMove82), (EN.Certificate.SharedKeys.v22396, maskMove41), (EN.Certificate.SharedKeys.v24293, maskMove83), (EN.Certificate.SharedKeys.v24364, maskMove42), (EN.Certificate.SharedKeys.v26027, maskMove70), (EN.Certificate.SharedKeys.v26216, maskMove43), (EN.Certificate.SharedKeys.v26773, maskMove71), (EN.Certificate.SharedKeys.v26905, maskMove44), (EN.Certificate.SharedKeys.v26027, maskMove84), (EN.Certificate.SharedKeys.v26216, maskMove45), (EN.Certificate.SharedKeys.v26773, maskMove85), (EN.Certificate.SharedKeys.v26905, maskMove46), (EN.Certificate.SharedKeys.v30324, maskMove72), (EN.Certificate.SharedKeys.v30366, maskMove47), (EN.Certificate.SharedKeys.v30776, maskMove73), (EN.Certificate.SharedKeys.v30827, maskMove48), (EN.Certificate.SharedKeys.v31635, maskMove86), (EN.Certificate.SharedKeys.v31674, maskMove57), (EN.Certificate.SharedKeys.v31674, maskMove87), (EN.Certificate.SharedKeys.v31716, maskMove58), (EN.Certificate.SharedKeys.v31748, maskMove78), (EN.Certificate.SharedKeys.v31811, maskMove59), (EN.Certificate.SharedKeys.v31811, maskMove79), (EN.Certificate.SharedKeys.v31877, maskMove60), (EN.Certificate.SharedKeys.v31748, maskMove88), (EN.Certificate.SharedKeys.v31811, maskMove61), (EN.Certificate.SharedKeys.v31811, maskMove89), (EN.Certificate.SharedKeys.v31877, maskMove62), (EN.Certificate.SharedKeys.v31914, maskMove80), (EN.Certificate.SharedKeys.v31966, maskMove63), (EN.Certificate.SharedKeys.v31966, maskMove81), (EN.Certificate.SharedKeys.v32017, maskMove64)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex4 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨759, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-228087) 67108864, #[(⟨6, 759, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39534, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43895, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48045, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48627, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48629, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48631, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48636, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48639, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05885, maskMove32), (EN.Certificate.SharedKeys.v21958, maskMove82), (EN.Certificate.SharedKeys.v22396, maskMove41), (EN.Certificate.SharedKeys.v24293, maskMove83), (EN.Certificate.SharedKeys.v24364, maskMove42), (EN.Certificate.SharedKeys.v26027, maskMove70), (EN.Certificate.SharedKeys.v26216, maskMove43), (EN.Certificate.SharedKeys.v26773, maskMove71), (EN.Certificate.SharedKeys.v26905, maskMove44), (EN.Certificate.SharedKeys.v26027, maskMove84), (EN.Certificate.SharedKeys.v26216, maskMove45), (EN.Certificate.SharedKeys.v26773, maskMove85), (EN.Certificate.SharedKeys.v26905, maskMove46), (EN.Certificate.SharedKeys.v30324, maskMove72), (EN.Certificate.SharedKeys.v30366, maskMove47), (EN.Certificate.SharedKeys.v30776, maskMove73), (EN.Certificate.SharedKeys.v30827, maskMove48), (EN.Certificate.SharedKeys.v31635, maskMove86), (EN.Certificate.SharedKeys.v31674, maskMove57), (EN.Certificate.SharedKeys.v31674, maskMove87), (EN.Certificate.SharedKeys.v31716, maskMove58), (EN.Certificate.SharedKeys.v31748, maskMove78), (EN.Certificate.SharedKeys.v31811, maskMove59), (EN.Certificate.SharedKeys.v31811, maskMove79), (EN.Certificate.SharedKeys.v31877, maskMove60), (EN.Certificate.SharedKeys.v31748, maskMove88), (EN.Certificate.SharedKeys.v31811, maskMove61), (EN.Certificate.SharedKeys.v31811, maskMove89), (EN.Certificate.SharedKeys.v31877, maskMove62), (EN.Certificate.SharedKeys.v31914, maskMove80), (EN.Certificate.SharedKeys.v31966, maskMove63), (EN.Certificate.SharedKeys.v31966, maskMove81), (EN.Certificate.SharedKeys.v32017, maskMove64)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex4 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 2 ⟨63, (0, 1), (0, 2), #[1, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-517489) 33554432, #[(⟨4, 63, 0, 1, #[1, 0, 1, 0]⟩, 1), (⟨4, 63, 0, 1, #[2, 0, 1, 0]⟩, -1), (⟨5, 191, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 511, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 0, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 1023, 0, 1, #[1, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00715, maskMove90), (EN.Certificate.SharedKeys.v02306, maskMove0), (EN.Certificate.SharedKeys.v03304, maskMove91), (EN.Certificate.SharedKeys.v03305, maskMove92), (EN.Certificate.SharedKeys.v03663, maskMove93), (EN.Certificate.SharedKeys.v03369, maskMove94), (EN.Certificate.SharedKeys.v03682, maskMove95), (EN.Certificate.SharedKeys.v03684, maskMove96), (EN.Certificate.SharedKeys.v03777, maskMove97)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 2 ⟨63, (0, 1), (0, 2), #[1, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-1412041) 67108864, #[(⟨4, 63, 0, 1, #[1, 0, 1, 0]⟩, 1), (⟨4, 63, 0, 1, #[1, 0, 2, 0]⟩, -1), (⟨5, 191, 0, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 511, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 1023, 0, 1, #[1, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00711, maskMove90), (EN.Certificate.SharedKeys.v02343, maskMove98), (EN.Certificate.SharedKeys.v03305, maskMove92), (EN.Certificate.SharedKeys.v03406, maskMove99), (EN.Certificate.SharedKeys.v03663, maskMove93), (EN.Certificate.SharedKeys.v03461, maskMove100), (EN.Certificate.SharedKeys.v03684, maskMove96), (EN.Certificate.SharedKeys.v03742, maskMove101), (EN.Certificate.SharedKeys.v03777, maskMove97)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex2 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 2 ⟨63, (0, 1), (0, 2), #[1, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-4419801) 67108864, #[(⟨4, 63, 0, 1, #[1, 0, 1, 0]⟩, 1), (⟨4, 63, 0, 1, #[1, 1, 1, 0]⟩, -1), (⟨5, 191, 0, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 511, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 511, 0, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 1023, 0, 1, #[1, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00712, maskMove90), (EN.Certificate.SharedKeys.v02337, maskMove102), (EN.Certificate.SharedKeys.v03304, maskMove91), (EN.Certificate.SharedKeys.v03406, maskMove99), (EN.Certificate.SharedKeys.v03663, maskMove93), (EN.Certificate.SharedKeys.v03451, maskMove103), (EN.Certificate.SharedKeys.v03682, maskMove95), (EN.Certificate.SharedKeys.v03742, maskMove101), (EN.Certificate.SharedKeys.v03777, maskMove97)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 2 ⟨63, (0, 1), (0, 2), #[1, 0, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-2313749) 67108864, #[(⟨4, 63, 0, 1, #[1, 0, 1, 0]⟩, 1), (⟨4, 63, 0, 1, #[1, 0, 1, 1]⟩, -1), (⟨5, 191, 4, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 7, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 511, 0, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 1023, 0, 1, #[1, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00710, maskMove90), (EN.Certificate.SharedKeys.v02413, maskMove104), (EN.Certificate.SharedKeys.v03369, maskMove94), (EN.Certificate.SharedKeys.v03451, maskMove103), (EN.Certificate.SharedKeys.v03682, maskMove95), (EN.Certificate.SharedKeys.v03461, maskMove100), (EN.Certificate.SharedKeys.v03684, maskMove96), (EN.Certificate.SharedKeys.v03742, maskMove101), (EN.Certificate.SharedKeys.v03777, maskMove97)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex3 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-21667) 8388608, #[(⟨5, 191, 0, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 759, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02338, maskMove0), (EN.Certificate.SharedKeys.v05894, maskMove105), (EN.Certificate.SharedKeys.v06841, maskMove2), (EN.Certificate.SharedKeys.v08940, maskMove3), (EN.Certificate.SharedKeys.v09386, maskMove4), (EN.Certificate.SharedKeys.v08947, maskMove5), (EN.Certificate.SharedKeys.v09393, maskMove6), (EN.Certificate.SharedKeys.v12160, maskMove7), (EN.Certificate.SharedKeys.v12254, maskMove8), (EN.Certificate.SharedKeys.v13040, maskMove106), (EN.Certificate.SharedKeys.v13224, maskMove10), (EN.Certificate.SharedKeys.v13878, maskMove11), (EN.Certificate.SharedKeys.v14154, maskMove12), (EN.Certificate.SharedKeys.v13885, maskMove13), (EN.Certificate.SharedKeys.v14161, maskMove14), (EN.Certificate.SharedKeys.v14365, maskMove15), (EN.Certificate.SharedKeys.v14457, maskMove16)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06432
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06448

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 3
  source := 191
  destination := 191
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 4
  source := 639
  destination := 639
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 895
  destination := 767
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 4
  source := 2687
  destination := 767
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 4
  source := 2943
  destination := 1791
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 4
  source := 8831
  destination := 767
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 9087
  destination := 1791
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 4
  source := 10879
  destination := 1791
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 4
  source := 11135
  destination := 5887
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 4
  source := 17023
  destination := 5919
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 17279
  destination := 5951
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 19071
  destination := 5951
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 19327
  destination := 6015
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 4
  source := 25215
  destination := 5951
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 25471
  destination := 6015
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 4
  source := 27263
  destination := 6015
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 27519
  destination := 6143
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 4
  source := 2671
  destination := 759
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 2927
  destination := 1783
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 10863
  destination := 1783
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 11119
  destination := 5879
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 19055
  destination := 5950
  witness := ⟨#[2, 3, 0, 4, 1, 5], #[2, 4, 0, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 19311
  destination := 6014
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 27247
  destination := 6014
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 27503
  destination := 6142
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 8815
  destination := 759
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 9071
  destination := 1783
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 25199
  destination := 5950
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 25455
  destination := 6014
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 17007
  destination := 5873
  witness := ⟨#[1, 2, 3, 4, 0, 5], #[4, 0, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 17263
  destination := 5950
  witness := ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 4
  source := 19055
  destination := 5950
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 4
  source := 879
  destination := 759
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 4
  source := 17263
  destination := 5950
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 4
  source := 759
  destination := 759
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 2551
  destination := 2551
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 3575
  destination := 3055
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 18935
  destination := 6895
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 19959
  destination := 7151
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 133623
  destination := 6895
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 134647
  destination := 7151
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 150007
  destination := 39663
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 151031
  destination := 39919
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 526839
  destination := 39550
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 527863
  destination := 41967
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 543223
  destination := 43895
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 544247
  destination := 44015
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 657911
  destination := 43895
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 658935
  destination := 44015
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 674295
  destination := 48047
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 675319
  destination := 48111
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1051127
  destination := 41965
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1052151
  destination := 41967
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1067511
  destination := 44013
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1068535
  destination := 44015
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1182199
  destination := 44013
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1183223
  destination := 44015
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1198583
  destination := 48109
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1199607
  destination := 48111
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1575415
  destination := 48625
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1576439
  destination := 48627
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1591799
  destination := 48629
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1592823
  destination := 48631
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1706487
  destination := 48629
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 1707511
  destination := 48631
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 1722871
  destination := 48637
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 1723895
  destination := 48639
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 3543
  destination := 2551
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 19927
  destination := 6895
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 134615
  destination := 6895
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 150999
  destination := 39663
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 527831
  destination := 41965
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 544215
  destination := 44013
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 658903
  destination := 44013
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 675287
  destination := 48109
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1052119
  destination := 39550
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1068503
  destination := 43895
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1183191
  destination := 43895
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1199575
  destination := 48047
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1576407
  destination := 48625
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1592791
  destination := 48629
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 1707479
  destination := 48629
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 1723863
  destination := 48637
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 18903
  destination := 6887
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 149975
  destination := 39655
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 543191
  destination := 43891
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 674263
  destination := 48045
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1067479
  destination := 43891
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1198551
  destination := 48045
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 1591767
  destination := 48628
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 1722839
  destination := 48636
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 133591
  destination := 6887
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 657879
  destination := 43891
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 1182167
  destination := 43891
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 1706455
  destination := 48628
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 526807
  destination := 39534
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 1575383
  destination := 48624
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 1051095
  destination := 39534
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-787083) 67108864, #[(⟨5, 191, 0, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5887, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02343, maskMove0), (EN.Certificate.SharedKeys.v04662, maskMove1), (EN.Certificate.SharedKeys.v06841, maskMove2), (EN.Certificate.SharedKeys.v06886, maskMove3), (EN.Certificate.SharedKeys.v09386, maskMove4), (EN.Certificate.SharedKeys.v06907, maskMove5), (EN.Certificate.SharedKeys.v09393, maskMove6), (EN.Certificate.SharedKeys.v09428, maskMove7), (EN.Certificate.SharedKeys.v12254, maskMove8), (EN.Certificate.SharedKeys.v12490, maskMove9), (EN.Certificate.SharedKeys.v13224, maskMove10), (EN.Certificate.SharedKeys.v13270, maskMove11), (EN.Certificate.SharedKeys.v14154, maskMove12), (EN.Certificate.SharedKeys.v13284, maskMove13), (EN.Certificate.SharedKeys.v14161, maskMove14), (EN.Certificate.SharedKeys.v14204, maskMove15), (EN.Certificate.SharedKeys.v14457, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (63617) 33554432, #[(⟨5, 191, 0, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 759, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5887, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02337, maskMove0), (EN.Certificate.SharedKeys.v05928, maskMove17), (EN.Certificate.SharedKeys.v06886, maskMove3), (EN.Certificate.SharedKeys.v08940, maskMove18), (EN.Certificate.SharedKeys.v09386, maskMove4), (EN.Certificate.SharedKeys.v08991, maskMove19), (EN.Certificate.SharedKeys.v09428, maskMove7), (EN.Certificate.SharedKeys.v12160, maskMove20), (EN.Certificate.SharedKeys.v12254, maskMove8), (EN.Certificate.SharedKeys.v13092, maskMove21), (EN.Certificate.SharedKeys.v13270, maskMove11), (EN.Certificate.SharedKeys.v13878, maskMove22), (EN.Certificate.SharedKeys.v14154, maskMove12), (EN.Certificate.SharedKeys.v13928, maskMove23), (EN.Certificate.SharedKeys.v14204, maskMove15), (EN.Certificate.SharedKeys.v14365, maskMove24), (EN.Certificate.SharedKeys.v14457, maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-70923) 16777216, #[(⟨5, 191, 0, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 759, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5887, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02336, maskMove0), (EN.Certificate.SharedKeys.v05945, maskMove25), (EN.Certificate.SharedKeys.v06907, maskMove5), (EN.Certificate.SharedKeys.v08947, maskMove26), (EN.Certificate.SharedKeys.v09393, maskMove6), (EN.Certificate.SharedKeys.v08991, maskMove19), (EN.Certificate.SharedKeys.v09428, maskMove7), (EN.Certificate.SharedKeys.v12160, maskMove20), (EN.Certificate.SharedKeys.v12254, maskMove8), (EN.Certificate.SharedKeys.v13101, maskMove27), (EN.Certificate.SharedKeys.v13284, maskMove13), (EN.Certificate.SharedKeys.v13885, maskMove28), (EN.Certificate.SharedKeys.v14161, maskMove14), (EN.Certificate.SharedKeys.v13928, maskMove23), (EN.Certificate.SharedKeys.v14204, maskMove15), (EN.Certificate.SharedKeys.v14365, maskMove24), (EN.Certificate.SharedKeys.v14457, maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (99753) 33554432, #[(⟨5, 191, 0, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 5873, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02335, maskMove0), (EN.Certificate.SharedKeys.v11998, maskMove29), (EN.Certificate.SharedKeys.v12490, maskMove9), (EN.Certificate.SharedKeys.v13040, maskMove30), (EN.Certificate.SharedKeys.v13224, maskMove10), (EN.Certificate.SharedKeys.v13092, maskMove21), (EN.Certificate.SharedKeys.v13270, maskMove11), (EN.Certificate.SharedKeys.v13878, maskMove22), (EN.Certificate.SharedKeys.v14154, maskMove12), (EN.Certificate.SharedKeys.v13101, maskMove27), (EN.Certificate.SharedKeys.v13284, maskMove13), (EN.Certificate.SharedKeys.v13885, maskMove28), (EN.Certificate.SharedKeys.v14161, maskMove14), (EN.Certificate.SharedKeys.v13928, maskMove23), (EN.Certificate.SharedKeys.v14204, maskMove15), (EN.Certificate.SharedKeys.v14365, maskMove24), (EN.Certificate.SharedKeys.v14457, maskMove16)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-1157787) 67108864, #[(⟨5, 191, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 191, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 639, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5887, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02306, maskMove0), (EN.Certificate.SharedKeys.v04650, maskMove1), (EN.Certificate.SharedKeys.v06821, maskMove2), (EN.Certificate.SharedKeys.v06822, maskMove3), (EN.Certificate.SharedKeys.v09367, maskMove4), (EN.Certificate.SharedKeys.v06865, maskMove5), (EN.Certificate.SharedKeys.v09372, maskMove6), (EN.Certificate.SharedKeys.v09374, maskMove7), (EN.Certificate.SharedKeys.v12243, maskMove8), (EN.Certificate.SharedKeys.v12479, maskMove9), (EN.Certificate.SharedKeys.v13198, maskMove10), (EN.Certificate.SharedKeys.v13199, maskMove11), (EN.Certificate.SharedKeys.v14112, maskMove12), (EN.Certificate.SharedKeys.v13242, maskMove13), (EN.Certificate.SharedKeys.v14117, maskMove14), (EN.Certificate.SharedKeys.v14119, maskMove15), (EN.Certificate.SharedKeys.v14428, maskMove16)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-892233) 67108864, #[(⟨5, 191, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 191, 0, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 759, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5887, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6143, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02301, maskMove0), (EN.Certificate.SharedKeys.v05893, maskMove17), (EN.Certificate.SharedKeys.v06822, maskMove3), (EN.Certificate.SharedKeys.v08919, maskMove18), (EN.Certificate.SharedKeys.v09367, maskMove4), (EN.Certificate.SharedKeys.v08926, maskMove19), (EN.Certificate.SharedKeys.v09374, maskMove7), (EN.Certificate.SharedKeys.v12147, maskMove20), (EN.Certificate.SharedKeys.v12243, maskMove8), (EN.Certificate.SharedKeys.v13038, maskMove31), (EN.Certificate.SharedKeys.v13199, maskMove11), (EN.Certificate.SharedKeys.v13836, maskMove22), (EN.Certificate.SharedKeys.v14112, maskMove12), (EN.Certificate.SharedKeys.v13843, maskMove23), (EN.Certificate.SharedKeys.v14119, maskMove15), (EN.Certificate.SharedKeys.v14336, maskMove24), (EN.Certificate.SharedKeys.v14428, maskMove16)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-2213549) 67108864, #[(⟨5, 191, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 191, 0, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 759, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5887, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6143, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02302, maskMove0), (EN.Certificate.SharedKeys.v05892, maskMove32), (EN.Certificate.SharedKeys.v06821, maskMove2), (EN.Certificate.SharedKeys.v08919, maskMove18), (EN.Certificate.SharedKeys.v09367, maskMove4), (EN.Certificate.SharedKeys.v08924, maskMove26), (EN.Certificate.SharedKeys.v09372, maskMove6), (EN.Certificate.SharedKeys.v12147, maskMove20), (EN.Certificate.SharedKeys.v12243, maskMove8), (EN.Certificate.SharedKeys.v13037, maskMove33), (EN.Certificate.SharedKeys.v13198, maskMove10), (EN.Certificate.SharedKeys.v13836, maskMove22), (EN.Certificate.SharedKeys.v14112, maskMove12), (EN.Certificate.SharedKeys.v13841, maskMove28), (EN.Certificate.SharedKeys.v14117, maskMove14), (EN.Certificate.SharedKeys.v14336, maskMove24), (EN.Certificate.SharedKeys.v14428, maskMove16)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-307559) 33554432, #[(⟨5, 191, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 191, 0, 1, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 759, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5887, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6143, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02300, maskMove0), (EN.Certificate.SharedKeys.v05915, maskMove25), (EN.Certificate.SharedKeys.v06865, maskMove5), (EN.Certificate.SharedKeys.v08924, maskMove26), (EN.Certificate.SharedKeys.v09372, maskMove6), (EN.Certificate.SharedKeys.v08926, maskMove19), (EN.Certificate.SharedKeys.v09374, maskMove7), (EN.Certificate.SharedKeys.v12147, maskMove20), (EN.Certificate.SharedKeys.v12243, maskMove8), (EN.Certificate.SharedKeys.v13064, maskMove27), (EN.Certificate.SharedKeys.v13242, maskMove13), (EN.Certificate.SharedKeys.v13841, maskMove28), (EN.Certificate.SharedKeys.v14117, maskMove14), (EN.Certificate.SharedKeys.v13843, maskMove23), (EN.Certificate.SharedKeys.v14119, maskMove15), (EN.Certificate.SharedKeys.v14336, maskMove24), (EN.Certificate.SharedKeys.v14428, maskMove16)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-183507) 8388608, #[(⟨5, 191, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 191, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 5873, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5919, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6143, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02299, maskMove0), (EN.Certificate.SharedKeys.v11991, maskMove29), (EN.Certificate.SharedKeys.v12479, maskMove9), (EN.Certificate.SharedKeys.v13037, maskMove33), (EN.Certificate.SharedKeys.v13198, maskMove10), (EN.Certificate.SharedKeys.v13038, maskMove31), (EN.Certificate.SharedKeys.v13199, maskMove11), (EN.Certificate.SharedKeys.v13836, maskMove22), (EN.Certificate.SharedKeys.v14112, maskMove12), (EN.Certificate.SharedKeys.v13064, maskMove27), (EN.Certificate.SharedKeys.v13242, maskMove13), (EN.Certificate.SharedKeys.v13841, maskMove28), (EN.Certificate.SharedKeys.v14117, maskMove14), (EN.Certificate.SharedKeys.v13843, maskMove23), (EN.Certificate.SharedKeys.v14119, maskMove15), (EN.Certificate.SharedKeys.v14336, maskMove24), (EN.Certificate.SharedKeys.v14428, maskMove16)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨759, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (181179) 16777216, #[(⟨6, 759, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39919, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05894, maskMove34), (EN.Certificate.SharedKeys.v16486, maskMove35), (EN.Certificate.SharedKeys.v17255, maskMove36), (EN.Certificate.SharedKeys.v18558, maskMove37), (EN.Certificate.SharedKeys.v19356, maskMove38), (EN.Certificate.SharedKeys.v18559, maskMove39), (EN.Certificate.SharedKeys.v19357, maskMove40), (EN.Certificate.SharedKeys.v22613, maskMove41), (EN.Certificate.SharedKeys.v23183, maskMove42), (EN.Certificate.SharedKeys.v22397, maskMove43), (EN.Certificate.SharedKeys.v24366, maskMove44), (EN.Certificate.SharedKeys.v26217, maskMove45), (EN.Certificate.SharedKeys.v26907, maskMove46), (EN.Certificate.SharedKeys.v26219, maskMove47), (EN.Certificate.SharedKeys.v26908, maskMove48), (EN.Certificate.SharedKeys.v30368, maskMove49), (EN.Certificate.SharedKeys.v30829, maskMove50), (EN.Certificate.SharedKeys.v24297, maskMove51), (EN.Certificate.SharedKeys.v24369, maskMove52), (EN.Certificate.SharedKeys.v26778, maskMove53), (EN.Certificate.SharedKeys.v26911, maskMove54), (EN.Certificate.SharedKeys.v26779, maskMove55), (EN.Certificate.SharedKeys.v26912, maskMove56), (EN.Certificate.SharedKeys.v30780, maskMove57), (EN.Certificate.SharedKeys.v30832, maskMove58), (EN.Certificate.SharedKeys.v31675, maskMove59), (EN.Certificate.SharedKeys.v31717, maskMove60), (EN.Certificate.SharedKeys.v31812, maskMove61), (EN.Certificate.SharedKeys.v31878, maskMove62), (EN.Certificate.SharedKeys.v31813, maskMove63), (EN.Certificate.SharedKeys.v31879, maskMove64), (EN.Certificate.SharedKeys.v31967, maskMove65), (EN.Certificate.SharedKeys.v32018, maskMove66)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨759, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-362565) 33554432, #[(⟨6, 759, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39919, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05893, maskMove34), (EN.Certificate.SharedKeys.v16488, maskMove67), (EN.Certificate.SharedKeys.v17255, maskMove36), (EN.Certificate.SharedKeys.v18562, maskMove68), (EN.Certificate.SharedKeys.v19356, maskMove38), (EN.Certificate.SharedKeys.v18563, maskMove69), (EN.Certificate.SharedKeys.v19357, maskMove40), (EN.Certificate.SharedKeys.v22616, maskMove70), (EN.Certificate.SharedKeys.v23183, maskMove42), (EN.Certificate.SharedKeys.v24294, maskMove71), (EN.Certificate.SharedKeys.v24366, maskMove44), (EN.Certificate.SharedKeys.v26774, maskMove72), (EN.Certificate.SharedKeys.v26907, maskMove46), (EN.Certificate.SharedKeys.v26775, maskMove73), (EN.Certificate.SharedKeys.v26908, maskMove48), (EN.Certificate.SharedKeys.v30777, maskMove74), (EN.Certificate.SharedKeys.v30829, maskMove50), (EN.Certificate.SharedKeys.v22402, maskMove75), (EN.Certificate.SharedKeys.v24369, maskMove52), (EN.Certificate.SharedKeys.v26221, maskMove76), (EN.Certificate.SharedKeys.v26911, maskMove54), (EN.Certificate.SharedKeys.v26223, maskMove77), (EN.Certificate.SharedKeys.v26912, maskMove56), (EN.Certificate.SharedKeys.v30370, maskMove78), (EN.Certificate.SharedKeys.v30832, maskMove58), (EN.Certificate.SharedKeys.v31677, maskMove79), (EN.Certificate.SharedKeys.v31717, maskMove60), (EN.Certificate.SharedKeys.v31815, maskMove80), (EN.Certificate.SharedKeys.v31878, maskMove62), (EN.Certificate.SharedKeys.v31816, maskMove81), (EN.Certificate.SharedKeys.v31879, maskMove64), (EN.Certificate.SharedKeys.v31969, maskMove82), (EN.Certificate.SharedKeys.v32018, maskMove66)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨759, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-493561) 67108864, #[(⟨6, 759, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6887, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39919, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05892, maskMove34), (EN.Certificate.SharedKeys.v18375, maskMove83), (EN.Certificate.SharedKeys.v18558, maskMove37), (EN.Certificate.SharedKeys.v18562, maskMove68), (EN.Certificate.SharedKeys.v19356, maskMove38), (EN.Certificate.SharedKeys.v22501, maskMove84), (EN.Certificate.SharedKeys.v22613, maskMove41), (EN.Certificate.SharedKeys.v22616, maskMove70), (EN.Certificate.SharedKeys.v23183, maskMove42), (EN.Certificate.SharedKeys.v26028, maskMove85), (EN.Certificate.SharedKeys.v26217, maskMove45), (EN.Certificate.SharedKeys.v26774, maskMove72), (EN.Certificate.SharedKeys.v26907, maskMove46), (EN.Certificate.SharedKeys.v30325, maskMove86), (EN.Certificate.SharedKeys.v30368, maskMove49), (EN.Certificate.SharedKeys.v30777, maskMove74), (EN.Certificate.SharedKeys.v30829, maskMove50), (EN.Certificate.SharedKeys.v26031, maskMove87), (EN.Certificate.SharedKeys.v26778, maskMove53), (EN.Certificate.SharedKeys.v26221, maskMove76), (EN.Certificate.SharedKeys.v26911, maskMove54), (EN.Certificate.SharedKeys.v30327, maskMove88), (EN.Certificate.SharedKeys.v30780, maskMove57), (EN.Certificate.SharedKeys.v30370, maskMove78), (EN.Certificate.SharedKeys.v30832, maskMove58), (EN.Certificate.SharedKeys.v31749, maskMove89), (EN.Certificate.SharedKeys.v31812, maskMove61), (EN.Certificate.SharedKeys.v31815, maskMove80), (EN.Certificate.SharedKeys.v31878, maskMove62), (EN.Certificate.SharedKeys.v31915, maskMove90), (EN.Certificate.SharedKeys.v31967, maskMove65), (EN.Certificate.SharedKeys.v31969, maskMove82), (EN.Certificate.SharedKeys.v32018, maskMove66)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨759, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (47139) 8388608, #[(⟨6, 759, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6887, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39919, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05891, maskMove34), (EN.Certificate.SharedKeys.v18376, maskMove91), (EN.Certificate.SharedKeys.v18559, maskMove39), (EN.Certificate.SharedKeys.v18563, maskMove69), (EN.Certificate.SharedKeys.v19357, maskMove40), (EN.Certificate.SharedKeys.v22501, maskMove84), (EN.Certificate.SharedKeys.v22613, maskMove41), (EN.Certificate.SharedKeys.v22616, maskMove70), (EN.Certificate.SharedKeys.v23183, maskMove42), (EN.Certificate.SharedKeys.v26029, maskMove92), (EN.Certificate.SharedKeys.v26219, maskMove47), (EN.Certificate.SharedKeys.v26775, maskMove73), (EN.Certificate.SharedKeys.v26908, maskMove48), (EN.Certificate.SharedKeys.v30325, maskMove86), (EN.Certificate.SharedKeys.v30368, maskMove49), (EN.Certificate.SharedKeys.v30777, maskMove74), (EN.Certificate.SharedKeys.v30829, maskMove50), (EN.Certificate.SharedKeys.v26033, maskMove93), (EN.Certificate.SharedKeys.v26779, maskMove55), (EN.Certificate.SharedKeys.v26223, maskMove77), (EN.Certificate.SharedKeys.v26912, maskMove56), (EN.Certificate.SharedKeys.v30327, maskMove88), (EN.Certificate.SharedKeys.v30780, maskMove57), (EN.Certificate.SharedKeys.v30370, maskMove78), (EN.Certificate.SharedKeys.v30832, maskMove58), (EN.Certificate.SharedKeys.v31750, maskMove94), (EN.Certificate.SharedKeys.v31813, maskMove63), (EN.Certificate.SharedKeys.v31816, maskMove81), (EN.Certificate.SharedKeys.v31879, maskMove64), (EN.Certificate.SharedKeys.v31915, maskMove90), (EN.Certificate.SharedKeys.v31967, maskMove65), (EN.Certificate.SharedKeys.v31969, maskMove82), (EN.Certificate.SharedKeys.v32018, maskMove66)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex3 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨759, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (377797) 67108864, #[(⟨6, 759, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39534, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05890, maskMove34), (EN.Certificate.SharedKeys.v21959, maskMove95), (EN.Certificate.SharedKeys.v22397, maskMove43), (EN.Certificate.SharedKeys.v24294, maskMove71), (EN.Certificate.SharedKeys.v24366, maskMove44), (EN.Certificate.SharedKeys.v26028, maskMove85), (EN.Certificate.SharedKeys.v26217, maskMove45), (EN.Certificate.SharedKeys.v26774, maskMove72), (EN.Certificate.SharedKeys.v26907, maskMove46), (EN.Certificate.SharedKeys.v26029, maskMove92), (EN.Certificate.SharedKeys.v26219, maskMove47), (EN.Certificate.SharedKeys.v26775, maskMove73), (EN.Certificate.SharedKeys.v26908, maskMove48), (EN.Certificate.SharedKeys.v30325, maskMove86), (EN.Certificate.SharedKeys.v30368, maskMove49), (EN.Certificate.SharedKeys.v30777, maskMove74), (EN.Certificate.SharedKeys.v30829, maskMove50), (EN.Certificate.SharedKeys.v31636, maskMove96), (EN.Certificate.SharedKeys.v31675, maskMove59), (EN.Certificate.SharedKeys.v31677, maskMove79), (EN.Certificate.SharedKeys.v31717, maskMove60), (EN.Certificate.SharedKeys.v31749, maskMove89), (EN.Certificate.SharedKeys.v31812, maskMove61), (EN.Certificate.SharedKeys.v31815, maskMove80), (EN.Certificate.SharedKeys.v31878, maskMove62), (EN.Certificate.SharedKeys.v31750, maskMove94), (EN.Certificate.SharedKeys.v31813, maskMove63), (EN.Certificate.SharedKeys.v31816, maskMove81), (EN.Certificate.SharedKeys.v31879, maskMove64), (EN.Certificate.SharedKeys.v31915, maskMove90), (EN.Certificate.SharedKeys.v31967, maskMove65), (EN.Certificate.SharedKeys.v31969, maskMove82), (EN.Certificate.SharedKeys.v32018, maskMove66)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex4 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨759, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-85905) 16777216, #[(⟨6, 759, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39534, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05889, maskMove34), (EN.Certificate.SharedKeys.v21963, maskMove97), (EN.Certificate.SharedKeys.v24297, maskMove51), (EN.Certificate.SharedKeys.v22402, maskMove75), (EN.Certificate.SharedKeys.v24369, maskMove52), (EN.Certificate.SharedKeys.v26031, maskMove87), (EN.Certificate.SharedKeys.v26778, maskMove53), (EN.Certificate.SharedKeys.v26221, maskMove76), (EN.Certificate.SharedKeys.v26911, maskMove54), (EN.Certificate.SharedKeys.v26033, maskMove93), (EN.Certificate.SharedKeys.v26779, maskMove55), (EN.Certificate.SharedKeys.v26223, maskMove77), (EN.Certificate.SharedKeys.v26912, maskMove56), (EN.Certificate.SharedKeys.v30327, maskMove88), (EN.Certificate.SharedKeys.v30780, maskMove57), (EN.Certificate.SharedKeys.v30370, maskMove78), (EN.Certificate.SharedKeys.v30832, maskMove58), (EN.Certificate.SharedKeys.v31636, maskMove96), (EN.Certificate.SharedKeys.v31675, maskMove59), (EN.Certificate.SharedKeys.v31677, maskMove79), (EN.Certificate.SharedKeys.v31717, maskMove60), (EN.Certificate.SharedKeys.v31749, maskMove89), (EN.Certificate.SharedKeys.v31812, maskMove61), (EN.Certificate.SharedKeys.v31815, maskMove80), (EN.Certificate.SharedKeys.v31878, maskMove62), (EN.Certificate.SharedKeys.v31750, maskMove94), (EN.Certificate.SharedKeys.v31813, maskMove63), (EN.Certificate.SharedKeys.v31816, maskMove81), (EN.Certificate.SharedKeys.v31879, maskMove64), (EN.Certificate.SharedKeys.v31915, maskMove90), (EN.Certificate.SharedKeys.v31967, maskMove65), (EN.Certificate.SharedKeys.v31969, maskMove82), (EN.Certificate.SharedKeys.v32018, maskMove66)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex5 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-75871) 16777216, #[(⟨5, 191, 0, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1791, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1791, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5887, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6015, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 6015, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02322, maskMove0), (EN.Certificate.SharedKeys.v04656, maskMove1), (EN.Certificate.SharedKeys.v06834, maskMove2), (EN.Certificate.SharedKeys.v06879, maskMove3), (EN.Certificate.SharedKeys.v09380, maskMove4), (EN.Certificate.SharedKeys.v06879, maskMove5), (EN.Certificate.SharedKeys.v09380, maskMove6), (EN.Certificate.SharedKeys.v09416, maskMove7), (EN.Certificate.SharedKeys.v12248, maskMove8), (EN.Certificate.SharedKeys.v12453, maskMove9), (EN.Certificate.SharedKeys.v13205, maskMove10), (EN.Certificate.SharedKeys.v13249, maskMove11), (EN.Certificate.SharedKeys.v14126, maskMove12), (EN.Certificate.SharedKeys.v13249, maskMove13), (EN.Certificate.SharedKeys.v14126, maskMove14), (EN.Certificate.SharedKeys.v14179, maskMove15), (EN.Certificate.SharedKeys.v14434, maskMove16)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06448
end
