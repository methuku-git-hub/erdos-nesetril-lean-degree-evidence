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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693
public import ENReplay.Keys.P004
public import ENReplay.Keys.P009
public import ENReplay.Keys.P010
public import ENReplay.Keys.P011
public import ENReplay.Keys.P013
public import ENReplay.Keys.P014
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P037
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P042
public import ENReplay.Keys.P043
public import ENReplay.Keys.P044
public import ENReplay.Keys.P045
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030
public import ENReplay.Keys.P002
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size5Part001
public import EN.Certificate.ReplayCompact.Counts3Part000
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P001
public import ENReplay.Keys.P003
public import ENReplay.Keys.P005

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows04800

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 3
  source := 62
  destination := 62
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 4
  source := 8302
  destination := 693
  witness := ⟨#[1, 3, 2, 0, 4, 5], #[3, 0, 2, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 8318
  destination := 701
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 4
  source := 8558
  destination := 762
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 4
  source := 8574
  destination := 766
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 4
  source := 10350
  destination := 954
  witness := ⟨#[2, 4, 0, 1, 3, 5], #[2, 3, 0, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 10366
  destination := 1751
  witness := ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 4
  source := 10606
  destination := 1788
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 4
  source := 10622
  destination := 1789
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 4
  source := 24686
  destination := 1884
  witness := ⟨#[3, 4, 2, 0, 1, 5], #[3, 4, 2, 0, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 24702
  destination := 1885
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 24942
  destination := 1916
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 24958
  destination := 1917
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 4
  source := 26734
  destination := 2012
  witness := ⟨#[3, 5, 0, 1, 2, 4], #[2, 3, 4, 0, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 26750
  destination := 2013
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 4
  source := 26990
  destination := 2014
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 27006
  destination := 2015
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 4
  source := 126
  destination := 126
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 382
  destination := 254
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 2174
  destination := 701
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 2430
  destination := 766
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 16510
  destination := 926
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 16766
  destination := 958
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 18558
  destination := 1885
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 18814
  destination := 1917
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 2158
  destination := 693
  witness := ⟨#[1, 3, 0, 2, 4, 5], #[2, 0, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 2414
  destination := 762
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 18542
  destination := 1884
  witness := ⟨#[3, 4, 0, 2, 1, 5], #[2, 4, 3, 0, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 18798
  destination := 1916
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 366
  destination := 246
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 16750
  destination := 956
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 4
  source := 16494
  destination := 922
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 4
  source := 382
  destination := 254
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 4
  source := 8574
  destination := 766
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 4
  source := 8302
  destination := 693
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 4
  source := 24686
  destination := 1884
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 4
  source := 24942
  destination := 1916
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 4
  source := 366
  destination := 246
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 4
  source := 16750
  destination := 956
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 4
  source := 693
  destination := 693
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 2421
  destination := 2421
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 3445
  destination := 2925
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 18805
  destination := 2938
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 19829
  destination := 6893
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 133493
  destination := 6827
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 134517
  destination := 6893
  witness := ⟨#[1, 0, 4, 2, 6, 5, 3], #[1, 0, 3, 6, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 149877
  destination := 39533
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 150901
  destination := 39659
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 526709
  destination := 6844
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 527733
  destination := 39542
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 543093
  destination := 7100
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 544117
  destination := 39670
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 657781
  destination := 43815
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 658805
  destination := 43879
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 674165
  destination := 43893
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 675189
  destination := 44011
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1050997
  destination := 39538
  witness := ⟨#[2, 0, 5, 1, 6, 3, 4], #[1, 3, 0, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1052021
  destination := 39542
  witness := ⟨#[2, 0, 5, 1, 6, 4, 3], #[1, 3, 0, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1067381
  destination := 42222
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1068405
  destination := 43879
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1182069
  destination := 39666
  witness := ⟨#[2, 0, 5, 1, 6, 4, 3], #[1, 3, 0, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1183093
  destination := 39670
  witness := ⟨#[2, 0, 5, 1, 6, 4, 3], #[1, 3, 0, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1198453
  destination := 44010
  witness := ⟨#[2, 0, 4, 3, 6, 5, 1], #[1, 6, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1199477
  destination := 44011
  witness := ⟨#[2, 0, 4, 3, 6, 5, 1], #[1, 6, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 1575285
  destination := 44341
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 1576309
  destination := 44403
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 1591669
  destination := 44405
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 1592693
  destination := 44407
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 1706357
  destination := 44406
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 1707381
  destination := 44407
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1722741
  destination := 44413
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1723765
  destination := 44415
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 3413
  destination := 2421
  witness := ⟨#[1, 0, 3, 2, 5, 4, 6], #[1, 0, 3, 2, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 19797
  destination := 6827
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 134485
  destination := 2938
  witness := ⟨#[2, 0, 4, 1, 6, 3, 5], #[1, 3, 0, 5, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 150869
  destination := 39533
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 527701
  destination := 39538
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 544085
  destination := 39666
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 658773
  destination := 42222
  witness := ⟨#[2, 0, 6, 1, 4, 5, 3], #[1, 3, 0, 6, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 675157
  destination := 44010
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1051989
  destination := 6844
  witness := ⟨#[3, 0, 5, 1, 6, 2, 4], #[1, 3, 5, 0, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 1068373
  destination := 43815
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 1183061
  destination := 7100
  witness := ⟨#[3, 0, 5, 1, 6, 2, 4], #[1, 3, 5, 0, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 1199445
  destination := 43893
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 1576277
  destination := 44341
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1592661
  destination := 44406
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 1707349
  destination := 44405
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1723733
  destination := 44413
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 18773
  destination := 2922
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 149845
  destination := 39525
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 543061
  destination := 7092
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 674133
  destination := 43892
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 1067349
  destination := 42218
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 1198421
  destination := 43892
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 1591637
  destination := 44404
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 1722709
  destination := 44412
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 133461
  destination := 2922
  witness := ⟨#[2, 1, 4, 0, 5, 3, 6], #[3, 1, 0, 5, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 657749
  destination := 42218
  witness := ⟨#[2, 1, 6, 0, 3, 5, 4], #[3, 1, 0, 4, 6, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 1182037
  destination := 7092
  witness := ⟨#[3, 0, 5, 1, 6, 2, 4], #[1, 3, 5, 0, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 1706325
  destination := 44404
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 526677
  destination := 6828
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 5
  source := 1575253
  destination := 44340
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 5
  source := 1050965
  destination := 6828
  witness := ⟨#[3, 0, 4, 2, 6, 1, 5], #[1, 5, 3, 0, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨62, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-1142661) 33554432, #[(⟨5, 62, 4, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 62, 4, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 693, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 7, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1788, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1884, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2012, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 9, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01435, maskMove0), (EN.Certificate.SharedKeys.v05043, maskMove1), (EN.Certificate.SharedKeys.v05663, maskMove2), (EN.Certificate.SharedKeys.v06351, maskMove3), (EN.Certificate.SharedKeys.v06783, maskMove4), (EN.Certificate.SharedKeys.v07456, maskMove5), (EN.Certificate.SharedKeys.v08476, maskMove6), (EN.Certificate.SharedKeys.v09163, maskMove7), (EN.Certificate.SharedKeys.v09354, maskMove8), (EN.Certificate.SharedKeys.v09791, maskMove9), (EN.Certificate.SharedKeys.v10040, maskMove10), (EN.Certificate.SharedKeys.v10383, maskMove11), (EN.Certificate.SharedKeys.v10715, maskMove12), (EN.Certificate.SharedKeys.v10966, maskMove13), (EN.Certificate.SharedKeys.v11073, maskMove14), (EN.Certificate.SharedKeys.v11252, maskMove15), (EN.Certificate.SharedKeys.v11477, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨62, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-922645) 33554432, #[(⟨5, 62, 4, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 62, 4, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 126, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 7, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 254, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 766, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 926, 7, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 9, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 958, 7, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 9, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01443, maskMove0), (EN.Certificate.SharedKeys.v04124, maskMove17), (EN.Certificate.SharedKeys.v04369, maskMove18), (EN.Certificate.SharedKeys.v05661, maskMove19), (EN.Certificate.SharedKeys.v06781, maskMove20), (EN.Certificate.SharedKeys.v05663, maskMove2), (EN.Certificate.SharedKeys.v06783, maskMove4), (EN.Certificate.SharedKeys.v08476, maskMove6), (EN.Certificate.SharedKeys.v09354, maskMove8), (EN.Certificate.SharedKeys.v07282, maskMove21), (EN.Certificate.SharedKeys.v07849, maskMove22), (EN.Certificate.SharedKeys.v10039, maskMove23), (EN.Certificate.SharedKeys.v10714, maskMove24), (EN.Certificate.SharedKeys.v10040, maskMove10), (EN.Certificate.SharedKeys.v10715, maskMove12), (EN.Certificate.SharedKeys.v11073, maskMove14), (EN.Certificate.SharedKeys.v11477, maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨62, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (690535) 16777216, #[(⟨5, 62, 4, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 62, 4, 5, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 693, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 7, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1884, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01436, maskMove0), (EN.Certificate.SharedKeys.v05041, maskMove25), (EN.Certificate.SharedKeys.v05661, maskMove19), (EN.Certificate.SharedKeys.v06349, maskMove26), (EN.Certificate.SharedKeys.v06781, maskMove20), (EN.Certificate.SharedKeys.v07456, maskMove5), (EN.Certificate.SharedKeys.v08476, maskMove6), (EN.Certificate.SharedKeys.v09163, maskMove7), (EN.Certificate.SharedKeys.v09354, maskMove8), (EN.Certificate.SharedKeys.v09789, maskMove27), (EN.Certificate.SharedKeys.v10039, maskMove23), (EN.Certificate.SharedKeys.v10381, maskMove28), (EN.Certificate.SharedKeys.v10714, maskMove24), (EN.Certificate.SharedKeys.v10966, maskMove13), (EN.Certificate.SharedKeys.v11073, maskMove14), (EN.Certificate.SharedKeys.v11252, maskMove15), (EN.Certificate.SharedKeys.v11477, maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨62, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-3523989) 33554432, #[(⟨5, 62, 4, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 62, 4, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 246, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 254, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 766, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 956, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 7, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 9, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01439, maskMove0), (EN.Certificate.SharedKeys.v04219, maskMove29), (EN.Certificate.SharedKeys.v04369, maskMove18), (EN.Certificate.SharedKeys.v06349, maskMove26), (EN.Certificate.SharedKeys.v06781, maskMove20), (EN.Certificate.SharedKeys.v06351, maskMove3), (EN.Certificate.SharedKeys.v06783, maskMove4), (EN.Certificate.SharedKeys.v09163, maskMove7), (EN.Certificate.SharedKeys.v09354, maskMove8), (EN.Certificate.SharedKeys.v07602, maskMove30), (EN.Certificate.SharedKeys.v07849, maskMove22), (EN.Certificate.SharedKeys.v10381, maskMove28), (EN.Certificate.SharedKeys.v10714, maskMove24), (EN.Certificate.SharedKeys.v10383, maskMove11), (EN.Certificate.SharedKeys.v10715, maskMove12), (EN.Certificate.SharedKeys.v11252, maskMove15), (EN.Certificate.SharedKeys.v11477, maskMove16)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨62, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-81303) 67108864, #[(⟨5, 62, 4, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 62, 4, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 922, 7, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1884, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 7, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 9, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1884, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 956, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 7, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 9, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01434, maskMove0), (EN.Certificate.SharedKeys.v07079, maskMove31), (EN.Certificate.SharedKeys.v07282, maskMove21), (EN.Certificate.SharedKeys.v07602, maskMove30), (EN.Certificate.SharedKeys.v07849, maskMove22), (EN.Certificate.SharedKeys.v09789, maskMove27), (EN.Certificate.SharedKeys.v10039, maskMove23), (EN.Certificate.SharedKeys.v10381, maskMove28), (EN.Certificate.SharedKeys.v10714, maskMove24), (EN.Certificate.SharedKeys.v09791, maskMove9), (EN.Certificate.SharedKeys.v10040, maskMove10), (EN.Certificate.SharedKeys.v10383, maskMove11), (EN.Certificate.SharedKeys.v10715, maskMove12), (EN.Certificate.SharedKeys.v10966, maskMove13), (EN.Certificate.SharedKeys.v11073, maskMove14), (EN.Certificate.SharedKeys.v11252, maskMove15), (EN.Certificate.SharedKeys.v11477, maskMove16)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (1743537) 67108864, #[(⟨5, 62, 1, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 62, 1, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 126, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 0, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 0, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 926, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 6, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01347, maskMove0), (EN.Certificate.SharedKeys.v04088, maskMove17), (EN.Certificate.SharedKeys.v04338, maskMove32), (EN.Certificate.SharedKeys.v05521, maskMove19), (EN.Certificate.SharedKeys.v06684, maskMove20), (EN.Certificate.SharedKeys.v05579, maskMove2), (EN.Certificate.SharedKeys.v06732, maskMove33), (EN.Certificate.SharedKeys.v08375, maskMove6), (EN.Certificate.SharedKeys.v09260, maskMove8), (EN.Certificate.SharedKeys.v07258, maskMove21), (EN.Certificate.SharedKeys.v07802, maskMove22), (EN.Certificate.SharedKeys.v09892, maskMove23), (EN.Certificate.SharedKeys.v10518, maskMove24), (EN.Certificate.SharedKeys.v09942, maskMove10), (EN.Certificate.SharedKeys.v10575, maskMove12), (EN.Certificate.SharedKeys.v11035, maskMove14), (EN.Certificate.SharedKeys.v11443, maskMove16)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (675127) 67108864, #[(⟨5, 62, 1, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 62, 1, 4, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 693, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 954, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1884, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2012, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 6, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 6, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01335, maskMove0), (EN.Certificate.SharedKeys.v05042, maskMove34), (EN.Certificate.SharedKeys.v05579, maskMove2), (EN.Certificate.SharedKeys.v06288, maskMove3), (EN.Certificate.SharedKeys.v06732, maskMove33), (EN.Certificate.SharedKeys.v07418, maskMove5), (EN.Certificate.SharedKeys.v08375, maskMove6), (EN.Certificate.SharedKeys.v09113, maskMove7), (EN.Certificate.SharedKeys.v09260, maskMove8), (EN.Certificate.SharedKeys.v09788, maskMove35), (EN.Certificate.SharedKeys.v09942, maskMove10), (EN.Certificate.SharedKeys.v10350, maskMove36), (EN.Certificate.SharedKeys.v10575, maskMove12), (EN.Certificate.SharedKeys.v10944, maskMove13), (EN.Certificate.SharedKeys.v11035, maskMove14), (EN.Certificate.SharedKeys.v11218, maskMove15), (EN.Certificate.SharedKeys.v11443, maskMove16)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-2558149) 33554432, #[(⟨5, 62, 1, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 62, 1, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 246, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 254, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 3, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 956, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 6, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 6, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01342, maskMove0), (EN.Certificate.SharedKeys.v04231, maskMove37), (EN.Certificate.SharedKeys.v04338, maskMove32), (EN.Certificate.SharedKeys.v06230, maskMove26), (EN.Certificate.SharedKeys.v06684, maskMove20), (EN.Certificate.SharedKeys.v06288, maskMove3), (EN.Certificate.SharedKeys.v06732, maskMove33), (EN.Certificate.SharedKeys.v09113, maskMove7), (EN.Certificate.SharedKeys.v09260, maskMove8), (EN.Certificate.SharedKeys.v07608, maskMove38), (EN.Certificate.SharedKeys.v07802, maskMove22), (EN.Certificate.SharedKeys.v10294, maskMove28), (EN.Certificate.SharedKeys.v10518, maskMove24), (EN.Certificate.SharedKeys.v10350, maskMove36), (EN.Certificate.SharedKeys.v10575, maskMove12), (EN.Certificate.SharedKeys.v11218, maskMove15), (EN.Certificate.SharedKeys.v11443, maskMove16)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (214277) 67108864, #[(⟨5, 62, 1, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 62, 1, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 693, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 0, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 954, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 0, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 2, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1884, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2012, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 6, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 6, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01338, maskMove0), (EN.Certificate.SharedKeys.v04998, maskMove25), (EN.Certificate.SharedKeys.v05521, maskMove19), (EN.Certificate.SharedKeys.v06230, maskMove26), (EN.Certificate.SharedKeys.v06684, maskMove20), (EN.Certificate.SharedKeys.v07418, maskMove5), (EN.Certificate.SharedKeys.v08375, maskMove6), (EN.Certificate.SharedKeys.v09113, maskMove7), (EN.Certificate.SharedKeys.v09260, maskMove8), (EN.Certificate.SharedKeys.v09751, maskMove27), (EN.Certificate.SharedKeys.v09892, maskMove23), (EN.Certificate.SharedKeys.v10294, maskMove28), (EN.Certificate.SharedKeys.v10518, maskMove24), (EN.Certificate.SharedKeys.v10944, maskMove13), (EN.Certificate.SharedKeys.v11035, maskMove14), (EN.Certificate.SharedKeys.v11218, maskMove15), (EN.Certificate.SharedKeys.v11443, maskMove16)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-711465) 8388608, #[(⟨5, 62, 1, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 62, 1, 4, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 922, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 926, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1884, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 956, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1884, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2012, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 2, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 6, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 6, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01334, maskMove0), (EN.Certificate.SharedKeys.v07051, maskMove31), (EN.Certificate.SharedKeys.v07258, maskMove21), (EN.Certificate.SharedKeys.v07608, maskMove38), (EN.Certificate.SharedKeys.v07802, maskMove22), (EN.Certificate.SharedKeys.v09751, maskMove27), (EN.Certificate.SharedKeys.v09892, maskMove23), (EN.Certificate.SharedKeys.v10294, maskMove28), (EN.Certificate.SharedKeys.v10518, maskMove24), (EN.Certificate.SharedKeys.v09788, maskMove35), (EN.Certificate.SharedKeys.v09942, maskMove10), (EN.Certificate.SharedKeys.v10350, maskMove36), (EN.Certificate.SharedKeys.v10575, maskMove12), (EN.Certificate.SharedKeys.v10944, maskMove13), (EN.Certificate.SharedKeys.v11035, maskMove14), (EN.Certificate.SharedKeys.v11218, maskMove15), (EN.Certificate.SharedKeys.v11443, maskMove16)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-392695) 33554432, #[(⟨6, 693, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05043, maskMove39), (EN.Certificate.SharedKeys.v16270, maskMove40), (EN.Certificate.SharedKeys.v16923, maskMove41), (EN.Certificate.SharedKeys.v17066, maskMove42), (EN.Certificate.SharedKeys.v18490, maskMove43), (EN.Certificate.SharedKeys.v18032, maskMove44), (EN.Certificate.SharedKeys.v18501, maskMove45), (EN.Certificate.SharedKeys.v21939, maskMove46), (EN.Certificate.SharedKeys.v22568, maskMove47), (EN.Certificate.SharedKeys.v18288, maskMove48), (EN.Certificate.SharedKeys.v22246, maskMove49), (EN.Certificate.SharedKeys.v19210, maskMove50), (EN.Certificate.SharedKeys.v22822, maskMove51), (EN.Certificate.SharedKeys.v25653, maskMove52), (EN.Certificate.SharedKeys.v25809, maskMove53), (EN.Certificate.SharedKeys.v26131, maskMove54), (EN.Certificate.SharedKeys.v26681, maskMove55), (EN.Certificate.SharedKeys.v22098, maskMove56), (EN.Certificate.SharedKeys.v22257, maskMove57), (EN.Certificate.SharedKeys.v24783, maskMove58), (EN.Certificate.SharedKeys.v25827, maskMove59), (EN.Certificate.SharedKeys.v22735, maskMove60), (EN.Certificate.SharedKeys.v22832, maskMove61), (EN.Certificate.SharedKeys.v26648, maskMove62), (EN.Certificate.SharedKeys.v26714, maskMove63), (EN.Certificate.SharedKeys.v27487, maskMove64), (EN.Certificate.SharedKeys.v27752, maskMove65), (EN.Certificate.SharedKeys.v27802, maskMove66), (EN.Certificate.SharedKeys.v27923, maskMove67), (EN.Certificate.SharedKeys.v27864, maskMove68), (EN.Certificate.SharedKeys.v27930, maskMove69), (EN.Certificate.SharedKeys.v28020, maskMove70), (EN.Certificate.SharedKeys.v28069, maskMove71)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-372387) 4194304, #[(⟨6, 693, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05042, maskMove39), (EN.Certificate.SharedKeys.v16278, maskMove72), (EN.Certificate.SharedKeys.v16923, maskMove41), (EN.Certificate.SharedKeys.v18047, maskMove73), (EN.Certificate.SharedKeys.v18490, maskMove43), (EN.Certificate.SharedKeys.v17074, maskMove74), (EN.Certificate.SharedKeys.v18501, maskMove45), (EN.Certificate.SharedKeys.v21949, maskMove75), (EN.Certificate.SharedKeys.v22568, maskMove47), (EN.Certificate.SharedKeys.v22089, maskMove76), (EN.Certificate.SharedKeys.v22246, maskMove49), (EN.Certificate.SharedKeys.v22722, maskMove77), (EN.Certificate.SharedKeys.v22822, maskMove51), (EN.Certificate.SharedKeys.v24788, maskMove78), (EN.Certificate.SharedKeys.v25809, maskMove53), (EN.Certificate.SharedKeys.v26615, maskMove79), (EN.Certificate.SharedKeys.v26681, maskMove55), (EN.Certificate.SharedKeys.v18293, maskMove80), (EN.Certificate.SharedKeys.v22257, maskMove57), (EN.Certificate.SharedKeys.v25663, maskMove81), (EN.Certificate.SharedKeys.v25827, maskMove59), (EN.Certificate.SharedKeys.v19218, maskMove82), (EN.Certificate.SharedKeys.v22832, maskMove61), (EN.Certificate.SharedKeys.v26156, maskMove83), (EN.Certificate.SharedKeys.v26714, maskMove63), (EN.Certificate.SharedKeys.v27505, maskMove84), (EN.Certificate.SharedKeys.v27752, maskMove65), (EN.Certificate.SharedKeys.v27857, maskMove85), (EN.Certificate.SharedKeys.v27923, maskMove67), (EN.Certificate.SharedKeys.v27810, maskMove86), (EN.Certificate.SharedKeys.v27930, maskMove69), (EN.Certificate.SharedKeys.v28027, maskMove87), (EN.Certificate.SharedKeys.v28069, maskMove71)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex1 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-19475353) 67108864, #[(⟨6, 693, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2922, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05041, maskMove39), (EN.Certificate.SharedKeys.v16868, maskMove88), (EN.Certificate.SharedKeys.v17066, maskMove42), (EN.Certificate.SharedKeys.v18047, maskMove73), (EN.Certificate.SharedKeys.v18490, maskMove43), (EN.Certificate.SharedKeys.v21810, maskMove89), (EN.Certificate.SharedKeys.v21939, maskMove46), (EN.Certificate.SharedKeys.v21949, maskMove75), (EN.Certificate.SharedKeys.v22568, maskMove47), (EN.Certificate.SharedKeys.v19029, maskMove90), (EN.Certificate.SharedKeys.v19210, maskMove50), (EN.Certificate.SharedKeys.v22722, maskMove77), (EN.Certificate.SharedKeys.v22822, maskMove51), (EN.Certificate.SharedKeys.v26076, maskMove91), (EN.Certificate.SharedKeys.v26131, maskMove54), (EN.Certificate.SharedKeys.v26615, maskMove79), (EN.Certificate.SharedKeys.v26681, maskMove55), (EN.Certificate.SharedKeys.v24642, maskMove92), (EN.Certificate.SharedKeys.v24783, maskMove58), (EN.Certificate.SharedKeys.v25663, maskMove81), (EN.Certificate.SharedKeys.v25827, maskMove59), (EN.Certificate.SharedKeys.v26101, maskMove93), (EN.Certificate.SharedKeys.v26648, maskMove62), (EN.Certificate.SharedKeys.v26156, maskMove83), (EN.Certificate.SharedKeys.v26714, maskMove63), (EN.Certificate.SharedKeys.v27771, maskMove94), (EN.Certificate.SharedKeys.v27802, maskMove66), (EN.Certificate.SharedKeys.v27857, maskMove85), (EN.Certificate.SharedKeys.v27923, maskMove67), (EN.Certificate.SharedKeys.v27960, maskMove95), (EN.Certificate.SharedKeys.v28020, maskMove70), (EN.Certificate.SharedKeys.v28027, maskMove87), (EN.Certificate.SharedKeys.v28069, maskMove71)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex2 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-810387) 8388608, #[(⟨6, 693, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2922, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05040, maskMove39), (EN.Certificate.SharedKeys.v16860, maskMove96), (EN.Certificate.SharedKeys.v18032, maskMove44), (EN.Certificate.SharedKeys.v17074, maskMove74), (EN.Certificate.SharedKeys.v18501, maskMove45), (EN.Certificate.SharedKeys.v21810, maskMove89), (EN.Certificate.SharedKeys.v21939, maskMove46), (EN.Certificate.SharedKeys.v21949, maskMove75), (EN.Certificate.SharedKeys.v22568, maskMove47), (EN.Certificate.SharedKeys.v24629, maskMove97), (EN.Certificate.SharedKeys.v25653, maskMove52), (EN.Certificate.SharedKeys.v24788, maskMove78), (EN.Certificate.SharedKeys.v25809, maskMove53), (EN.Certificate.SharedKeys.v26076, maskMove91), (EN.Certificate.SharedKeys.v26131, maskMove54), (EN.Certificate.SharedKeys.v26615, maskMove79), (EN.Certificate.SharedKeys.v26681, maskMove55), (EN.Certificate.SharedKeys.v19040, maskMove98), (EN.Certificate.SharedKeys.v22735, maskMove60), (EN.Certificate.SharedKeys.v19218, maskMove82), (EN.Certificate.SharedKeys.v22832, maskMove61), (EN.Certificate.SharedKeys.v26101, maskMove93), (EN.Certificate.SharedKeys.v26648, maskMove62), (EN.Certificate.SharedKeys.v26156, maskMove83), (EN.Certificate.SharedKeys.v26714, maskMove63), (EN.Certificate.SharedKeys.v27779, maskMove99), (EN.Certificate.SharedKeys.v27864, maskMove68), (EN.Certificate.SharedKeys.v27810, maskMove86), (EN.Certificate.SharedKeys.v27930, maskMove69), (EN.Certificate.SharedKeys.v27960, maskMove95), (EN.Certificate.SharedKeys.v28020, maskMove70), (EN.Certificate.SharedKeys.v28027, maskMove87), (EN.Certificate.SharedKeys.v28069, maskMove71)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex3 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-5344423) 67108864, #[(⟨6, 693, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6828, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05039, maskMove39), (EN.Certificate.SharedKeys.v18067, maskMove100), (EN.Certificate.SharedKeys.v18288, maskMove48), (EN.Certificate.SharedKeys.v22089, maskMove76), (EN.Certificate.SharedKeys.v22246, maskMove49), (EN.Certificate.SharedKeys.v19029, maskMove90), (EN.Certificate.SharedKeys.v19210, maskMove50), (EN.Certificate.SharedKeys.v22722, maskMove77), (EN.Certificate.SharedKeys.v22822, maskMove51), (EN.Certificate.SharedKeys.v24629, maskMove97), (EN.Certificate.SharedKeys.v25653, maskMove52), (EN.Certificate.SharedKeys.v24788, maskMove78), (EN.Certificate.SharedKeys.v25809, maskMove53), (EN.Certificate.SharedKeys.v26076, maskMove91), (EN.Certificate.SharedKeys.v26131, maskMove54), (EN.Certificate.SharedKeys.v26615, maskMove79), (EN.Certificate.SharedKeys.v26681, maskMove55), (EN.Certificate.SharedKeys.v27454, maskMove101), (EN.Certificate.SharedKeys.v27487, maskMove64), (EN.Certificate.SharedKeys.v27505, maskMove84), (EN.Certificate.SharedKeys.v27752, maskMove65), (EN.Certificate.SharedKeys.v27771, maskMove94), (EN.Certificate.SharedKeys.v27802, maskMove66), (EN.Certificate.SharedKeys.v27857, maskMove85), (EN.Certificate.SharedKeys.v27923, maskMove67), (EN.Certificate.SharedKeys.v27779, maskMove99), (EN.Certificate.SharedKeys.v27864, maskMove68), (EN.Certificate.SharedKeys.v27810, maskMove86), (EN.Certificate.SharedKeys.v27930, maskMove69), (EN.Certificate.SharedKeys.v27960, maskMove95), (EN.Certificate.SharedKeys.v28020, maskMove70), (EN.Certificate.SharedKeys.v28027, maskMove87), (EN.Certificate.SharedKeys.v28069, maskMove71)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex4 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (827209) 67108864, #[(⟨6, 693, 2, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6828, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05038, maskMove39), (EN.Certificate.SharedKeys.v18081, maskMove102), (EN.Certificate.SharedKeys.v22098, maskMove56), (EN.Certificate.SharedKeys.v18293, maskMove80), (EN.Certificate.SharedKeys.v22257, maskMove57), (EN.Certificate.SharedKeys.v24642, maskMove92), (EN.Certificate.SharedKeys.v24783, maskMove58), (EN.Certificate.SharedKeys.v25663, maskMove81), (EN.Certificate.SharedKeys.v25827, maskMove59), (EN.Certificate.SharedKeys.v19040, maskMove98), (EN.Certificate.SharedKeys.v22735, maskMove60), (EN.Certificate.SharedKeys.v19218, maskMove82), (EN.Certificate.SharedKeys.v22832, maskMove61), (EN.Certificate.SharedKeys.v26101, maskMove93), (EN.Certificate.SharedKeys.v26648, maskMove62), (EN.Certificate.SharedKeys.v26156, maskMove83), (EN.Certificate.SharedKeys.v26714, maskMove63), (EN.Certificate.SharedKeys.v27454, maskMove101), (EN.Certificate.SharedKeys.v27487, maskMove64), (EN.Certificate.SharedKeys.v27505, maskMove84), (EN.Certificate.SharedKeys.v27752, maskMove65), (EN.Certificate.SharedKeys.v27771, maskMove94), (EN.Certificate.SharedKeys.v27802, maskMove66), (EN.Certificate.SharedKeys.v27857, maskMove85), (EN.Certificate.SharedKeys.v27923, maskMove67), (EN.Certificate.SharedKeys.v27779, maskMove99), (EN.Certificate.SharedKeys.v27864, maskMove68), (EN.Certificate.SharedKeys.v27810, maskMove86), (EN.Certificate.SharedKeys.v27930, maskMove69), (EN.Certificate.SharedKeys.v27960, maskMove95), (EN.Certificate.SharedKeys.v28020, maskMove70), (EN.Certificate.SharedKeys.v28027, maskMove87), (EN.Certificate.SharedKeys.v28069, maskMove71)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04800
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04816

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 3
  source := 62
  destination := 62
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 4
  source := 126
  destination := 126
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 382
  destination := 254
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 4
  source := 2174
  destination := 701
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 4
  source := 2430
  destination := 766
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 4
  source := 8318
  destination := 701
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 8574
  destination := 766
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 4
  source := 10366
  destination := 1751
  witness := ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 4
  source := 10622
  destination := 1789
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 4
  source := 16510
  destination := 926
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 16766
  destination := 958
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 18558
  destination := 1885
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 18814
  destination := 1917
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 4
  source := 24702
  destination := 1885
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 24958
  destination := 1917
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 4
  source := 26750
  destination := 2013
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 27006
  destination := 2015
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 4
  source := 8302
  destination := 693
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 8558
  destination := 762
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 10350
  destination := 954
  witness := ⟨#[2, 4, 0, 1, 3, 5], #[2, 3, 0, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 10606
  destination := 1788
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 24686
  destination := 1884
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 24942
  destination := 1916
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 26734
  destination := 2012
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 26990
  destination := 2014
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 366
  destination := 246
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 2414
  destination := 762
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 16750
  destination := 956
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 18798
  destination := 1916
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 2158
  destination := 693
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 18542
  destination := 1884
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 4
  source := 16494
  destination := 922
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 4
  source := 693
  destination := 693
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 2421
  destination := 2421
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 3445
  destination := 2925
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 18805
  destination := 2938
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 19829
  destination := 6893
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 133493
  destination := 6827
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 134517
  destination := 6893
  witness := ⟨#[1, 0, 4, 2, 6, 5, 3], #[1, 0, 3, 6, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 149877
  destination := 39533
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 150901
  destination := 39659
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 526709
  destination := 6844
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 527733
  destination := 39542
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 543093
  destination := 7100
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 544117
  destination := 39670
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 657781
  destination := 43815
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 658805
  destination := 43879
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 674165
  destination := 43893
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 675189
  destination := 44011
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1050997
  destination := 39538
  witness := ⟨#[2, 0, 5, 1, 6, 3, 4], #[1, 3, 0, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1052021
  destination := 39542
  witness := ⟨#[2, 0, 5, 1, 6, 4, 3], #[1, 3, 0, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1067381
  destination := 42222
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1068405
  destination := 43879
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1182069
  destination := 39666
  witness := ⟨#[2, 0, 5, 1, 6, 4, 3], #[1, 3, 0, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1183093
  destination := 39670
  witness := ⟨#[2, 0, 5, 1, 6, 4, 3], #[1, 3, 0, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1198453
  destination := 44010
  witness := ⟨#[2, 0, 4, 3, 6, 5, 1], #[1, 6, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1199477
  destination := 44011
  witness := ⟨#[2, 0, 4, 3, 6, 5, 1], #[1, 6, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1575285
  destination := 44341
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1576309
  destination := 44403
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1591669
  destination := 44405
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1592693
  destination := 44407
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1706357
  destination := 44406
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1707381
  destination := 44407
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1722741
  destination := 44413
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 1723765
  destination := 44415
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 3413
  destination := 2421
  witness := ⟨#[1, 0, 3, 2, 5, 4, 6], #[1, 0, 3, 2, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 19797
  destination := 6827
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 134485
  destination := 2938
  witness := ⟨#[2, 0, 4, 1, 6, 3, 5], #[1, 3, 0, 5, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 150869
  destination := 39533
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 527701
  destination := 39538
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 544085
  destination := 39666
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 658773
  destination := 42222
  witness := ⟨#[2, 0, 6, 1, 4, 5, 3], #[1, 3, 0, 6, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 675157
  destination := 44010
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1051989
  destination := 6844
  witness := ⟨#[3, 0, 4, 2, 6, 1, 5], #[1, 5, 3, 0, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1068373
  destination := 43815
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1183061
  destination := 7100
  witness := ⟨#[3, 0, 5, 1, 6, 2, 4], #[1, 3, 5, 0, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1199445
  destination := 43893
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1576277
  destination := 44341
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1592661
  destination := 44406
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1707349
  destination := 44405
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1723733
  destination := 44413
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 18773
  destination := 2922
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 149845
  destination := 39525
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 543061
  destination := 7092
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 674133
  destination := 43892
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1067349
  destination := 42218
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 1198421
  destination := 43892
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1591637
  destination := 44404
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1722709
  destination := 44412
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 133461
  destination := 2922
  witness := ⟨#[2, 0, 4, 1, 6, 3, 5], #[1, 3, 0, 5, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 657749
  destination := 42218
  witness := ⟨#[2, 0, 6, 1, 4, 5, 3], #[1, 3, 0, 6, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 1182037
  destination := 7092
  witness := ⟨#[3, 0, 5, 1, 6, 2, 4], #[1, 3, 5, 0, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 1706325
  destination := 44404
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 526677
  destination := 6828
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 1575253
  destination := 44340
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 1050965
  destination := 6828
  witness := ⟨#[3, 0, 4, 2, 6, 1, 5], #[1, 5, 3, 0, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 693
  destination := 693
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 526709
  destination := 6844
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 1706325
  destination := 44404
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 1707349
  destination := 44405
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-1412403) 67108864, #[(⟨5, 62, 3, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 62, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 126, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 926, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01385, maskMove0), (EN.Certificate.SharedKeys.v04101, maskMove1), (EN.Certificate.SharedKeys.v04351, maskMove2), (EN.Certificate.SharedKeys.v05619, maskMove3), (EN.Certificate.SharedKeys.v06743, maskMove4), (EN.Certificate.SharedKeys.v05621, maskMove5), (EN.Certificate.SharedKeys.v06744, maskMove6), (EN.Certificate.SharedKeys.v08422, maskMove7), (EN.Certificate.SharedKeys.v09274, maskMove8), (EN.Certificate.SharedKeys.v07216, maskMove9), (EN.Certificate.SharedKeys.v07750, maskMove10), (EN.Certificate.SharedKeys.v09948, maskMove11), (EN.Certificate.SharedKeys.v10581, maskMove12), (EN.Certificate.SharedKeys.v09949, maskMove13), (EN.Certificate.SharedKeys.v10582, maskMove14), (EN.Certificate.SharedKeys.v11049, maskMove15), (EN.Certificate.SharedKeys.v11457, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (3235029) 67108864, #[(⟨5, 62, 3, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 62, 3, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 693, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 954, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1788, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1884, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2012, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01377, maskMove0), (EN.Certificate.SharedKeys.v05049, maskMove17), (EN.Certificate.SharedKeys.v05621, maskMove5), (EN.Certificate.SharedKeys.v06302, maskMove18), (EN.Certificate.SharedKeys.v06744, maskMove6), (EN.Certificate.SharedKeys.v07473, maskMove19), (EN.Certificate.SharedKeys.v08422, maskMove7), (EN.Certificate.SharedKeys.v09127, maskMove20), (EN.Certificate.SharedKeys.v09274, maskMove8), (EN.Certificate.SharedKeys.v09761, maskMove21), (EN.Certificate.SharedKeys.v09949, maskMove13), (EN.Certificate.SharedKeys.v10310, maskMove22), (EN.Certificate.SharedKeys.v10582, maskMove14), (EN.Certificate.SharedKeys.v10958, maskMove23), (EN.Certificate.SharedKeys.v11049, maskMove15), (EN.Certificate.SharedKeys.v11232, maskMove24), (EN.Certificate.SharedKeys.v11457, maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-410951) 16777216, #[(⟨5, 62, 3, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 62, 3, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 246, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 254, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 956, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01381, maskMove0), (EN.Certificate.SharedKeys.v04248, maskMove25), (EN.Certificate.SharedKeys.v04351, maskMove2), (EN.Certificate.SharedKeys.v06300, maskMove26), (EN.Certificate.SharedKeys.v06743, maskMove4), (EN.Certificate.SharedKeys.v06302, maskMove18), (EN.Certificate.SharedKeys.v06744, maskMove6), (EN.Certificate.SharedKeys.v09127, maskMove20), (EN.Certificate.SharedKeys.v09274, maskMove8), (EN.Certificate.SharedKeys.v07565, maskMove27), (EN.Certificate.SharedKeys.v07750, maskMove10), (EN.Certificate.SharedKeys.v10308, maskMove28), (EN.Certificate.SharedKeys.v10581, maskMove12), (EN.Certificate.SharedKeys.v10310, maskMove22), (EN.Certificate.SharedKeys.v10582, maskMove14), (EN.Certificate.SharedKeys.v11232, maskMove24), (EN.Certificate.SharedKeys.v11457, maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (3303917) 33554432, #[(⟨5, 62, 3, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 62, 3, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 693, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 954, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1884, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2012, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01378, maskMove0), (EN.Certificate.SharedKeys.v05047, maskMove29), (EN.Certificate.SharedKeys.v05619, maskMove3), (EN.Certificate.SharedKeys.v06300, maskMove26), (EN.Certificate.SharedKeys.v06743, maskMove4), (EN.Certificate.SharedKeys.v07473, maskMove19), (EN.Certificate.SharedKeys.v08422, maskMove7), (EN.Certificate.SharedKeys.v09127, maskMove20), (EN.Certificate.SharedKeys.v09274, maskMove8), (EN.Certificate.SharedKeys.v09759, maskMove30), (EN.Certificate.SharedKeys.v09948, maskMove11), (EN.Certificate.SharedKeys.v10308, maskMove28), (EN.Certificate.SharedKeys.v10581, maskMove12), (EN.Certificate.SharedKeys.v10958, maskMove23), (EN.Certificate.SharedKeys.v11049, maskMove15), (EN.Certificate.SharedKeys.v11232, maskMove24), (EN.Certificate.SharedKeys.v11457, maskMove16)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-688679) 8388608, #[(⟨5, 62, 3, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 62, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 922, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 926, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1884, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 956, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1884, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2012, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01376, maskMove0), (EN.Certificate.SharedKeys.v07012, maskMove31), (EN.Certificate.SharedKeys.v07216, maskMove9), (EN.Certificate.SharedKeys.v07565, maskMove27), (EN.Certificate.SharedKeys.v07750, maskMove10), (EN.Certificate.SharedKeys.v09759, maskMove30), (EN.Certificate.SharedKeys.v09948, maskMove11), (EN.Certificate.SharedKeys.v10308, maskMove28), (EN.Certificate.SharedKeys.v10581, maskMove12), (EN.Certificate.SharedKeys.v09761, maskMove21), (EN.Certificate.SharedKeys.v09949, maskMove13), (EN.Certificate.SharedKeys.v10310, maskMove22), (EN.Certificate.SharedKeys.v10582, maskMove14), (EN.Certificate.SharedKeys.v10958, maskMove23), (EN.Certificate.SharedKeys.v11049, maskMove15), (EN.Certificate.SharedKeys.v11232, maskMove24), (EN.Certificate.SharedKeys.v11457, maskMove16)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-5646093) 67108864, #[(⟨6, 693, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05050, maskMove32), (EN.Certificate.SharedKeys.v16271, maskMove33), (EN.Certificate.SharedKeys.v16929, maskMove34), (EN.Certificate.SharedKeys.v17069, maskMove35), (EN.Certificate.SharedKeys.v18491, maskMove36), (EN.Certificate.SharedKeys.v18040, maskMove37), (EN.Certificate.SharedKeys.v18506, maskMove38), (EN.Certificate.SharedKeys.v21942, maskMove39), (EN.Certificate.SharedKeys.v22569, maskMove40), (EN.Certificate.SharedKeys.v18289, maskMove41), (EN.Certificate.SharedKeys.v22250, maskMove42), (EN.Certificate.SharedKeys.v19212, maskMove43), (EN.Certificate.SharedKeys.v22825, maskMove44), (EN.Certificate.SharedKeys.v25655, maskMove45), (EN.Certificate.SharedKeys.v25810, maskMove46), (EN.Certificate.SharedKeys.v26133, maskMove47), (EN.Certificate.SharedKeys.v26682, maskMove48), (EN.Certificate.SharedKeys.v22104, maskMove49), (EN.Certificate.SharedKeys.v22268, maskMove50), (EN.Certificate.SharedKeys.v24773, maskMove51), (EN.Certificate.SharedKeys.v25828, maskMove52), (EN.Certificate.SharedKeys.v22751, maskMove53), (EN.Certificate.SharedKeys.v22841, maskMove54), (EN.Certificate.SharedKeys.v26649, maskMove55), (EN.Certificate.SharedKeys.v26715, maskMove56), (EN.Certificate.SharedKeys.v27489, maskMove57), (EN.Certificate.SharedKeys.v27753, maskMove58), (EN.Certificate.SharedKeys.v27804, maskMove59), (EN.Certificate.SharedKeys.v27924, maskMove60), (EN.Certificate.SharedKeys.v27865, maskMove61), (EN.Certificate.SharedKeys.v27931, maskMove62), (EN.Certificate.SharedKeys.v28021, maskMove63), (EN.Certificate.SharedKeys.v28070, maskMove64)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1141501) 67108864, #[(⟨6, 693, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05049, maskMove32), (EN.Certificate.SharedKeys.v16279, maskMove65), (EN.Certificate.SharedKeys.v16929, maskMove34), (EN.Certificate.SharedKeys.v18049, maskMove66), (EN.Certificate.SharedKeys.v18491, maskMove36), (EN.Certificate.SharedKeys.v17079, maskMove67), (EN.Certificate.SharedKeys.v18506, maskMove38), (EN.Certificate.SharedKeys.v21951, maskMove68), (EN.Certificate.SharedKeys.v22569, maskMove40), (EN.Certificate.SharedKeys.v22092, maskMove69), (EN.Certificate.SharedKeys.v22250, maskMove42), (EN.Certificate.SharedKeys.v22726, maskMove70), (EN.Certificate.SharedKeys.v22825, maskMove44), (EN.Certificate.SharedKeys.v24798, maskMove71), (EN.Certificate.SharedKeys.v25810, maskMove46), (EN.Certificate.SharedKeys.v26616, maskMove72), (EN.Certificate.SharedKeys.v26682, maskMove48), (EN.Certificate.SharedKeys.v18292, maskMove73), (EN.Certificate.SharedKeys.v22268, maskMove50), (EN.Certificate.SharedKeys.v25659, maskMove74), (EN.Certificate.SharedKeys.v25828, maskMove52), (EN.Certificate.SharedKeys.v19223, maskMove75), (EN.Certificate.SharedKeys.v22841, maskMove54), (EN.Certificate.SharedKeys.v26160, maskMove76), (EN.Certificate.SharedKeys.v26715, maskMove56), (EN.Certificate.SharedKeys.v27509, maskMove77), (EN.Certificate.SharedKeys.v27753, maskMove58), (EN.Certificate.SharedKeys.v27858, maskMove78), (EN.Certificate.SharedKeys.v27924, maskMove60), (EN.Certificate.SharedKeys.v27811, maskMove79), (EN.Certificate.SharedKeys.v27931, maskMove62), (EN.Certificate.SharedKeys.v28028, maskMove80), (EN.Certificate.SharedKeys.v28070, maskMove64)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex1 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-402841) 33554432, #[(⟨6, 693, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2922, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05048, maskMove32), (EN.Certificate.SharedKeys.v16871, maskMove81), (EN.Certificate.SharedKeys.v17069, maskMove35), (EN.Certificate.SharedKeys.v18049, maskMove66), (EN.Certificate.SharedKeys.v18491, maskMove36), (EN.Certificate.SharedKeys.v21813, maskMove82), (EN.Certificate.SharedKeys.v21942, maskMove39), (EN.Certificate.SharedKeys.v21951, maskMove68), (EN.Certificate.SharedKeys.v22569, maskMove40), (EN.Certificate.SharedKeys.v19032, maskMove83), (EN.Certificate.SharedKeys.v19212, maskMove43), (EN.Certificate.SharedKeys.v22726, maskMove70), (EN.Certificate.SharedKeys.v22825, maskMove44), (EN.Certificate.SharedKeys.v26078, maskMove84), (EN.Certificate.SharedKeys.v26133, maskMove47), (EN.Certificate.SharedKeys.v26616, maskMove72), (EN.Certificate.SharedKeys.v26682, maskMove48), (EN.Certificate.SharedKeys.v24635, maskMove85), (EN.Certificate.SharedKeys.v24773, maskMove51), (EN.Certificate.SharedKeys.v25659, maskMove74), (EN.Certificate.SharedKeys.v25828, maskMove52), (EN.Certificate.SharedKeys.v26105, maskMove86), (EN.Certificate.SharedKeys.v26649, maskMove55), (EN.Certificate.SharedKeys.v26160, maskMove76), (EN.Certificate.SharedKeys.v26715, maskMove56), (EN.Certificate.SharedKeys.v27773, maskMove87), (EN.Certificate.SharedKeys.v27804, maskMove59), (EN.Certificate.SharedKeys.v27858, maskMove78), (EN.Certificate.SharedKeys.v27924, maskMove60), (EN.Certificate.SharedKeys.v27961, maskMove88), (EN.Certificate.SharedKeys.v28021, maskMove63), (EN.Certificate.SharedKeys.v28028, maskMove80), (EN.Certificate.SharedKeys.v28070, maskMove64)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex2 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-1704913) 67108864, #[(⟨6, 693, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2922, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05047, maskMove32), (EN.Certificate.SharedKeys.v16874, maskMove89), (EN.Certificate.SharedKeys.v18040, maskMove37), (EN.Certificate.SharedKeys.v17079, maskMove67), (EN.Certificate.SharedKeys.v18506, maskMove38), (EN.Certificate.SharedKeys.v21813, maskMove82), (EN.Certificate.SharedKeys.v21942, maskMove39), (EN.Certificate.SharedKeys.v21951, maskMove68), (EN.Certificate.SharedKeys.v22569, maskMove40), (EN.Certificate.SharedKeys.v24645, maskMove90), (EN.Certificate.SharedKeys.v25655, maskMove45), (EN.Certificate.SharedKeys.v24798, maskMove71), (EN.Certificate.SharedKeys.v25810, maskMove46), (EN.Certificate.SharedKeys.v26078, maskMove84), (EN.Certificate.SharedKeys.v26133, maskMove47), (EN.Certificate.SharedKeys.v26616, maskMove72), (EN.Certificate.SharedKeys.v26682, maskMove48), (EN.Certificate.SharedKeys.v19050, maskMove91), (EN.Certificate.SharedKeys.v22751, maskMove53), (EN.Certificate.SharedKeys.v19223, maskMove75), (EN.Certificate.SharedKeys.v22841, maskMove54), (EN.Certificate.SharedKeys.v26105, maskMove86), (EN.Certificate.SharedKeys.v26649, maskMove55), (EN.Certificate.SharedKeys.v26160, maskMove76), (EN.Certificate.SharedKeys.v26715, maskMove56), (EN.Certificate.SharedKeys.v27780, maskMove92), (EN.Certificate.SharedKeys.v27865, maskMove61), (EN.Certificate.SharedKeys.v27811, maskMove79), (EN.Certificate.SharedKeys.v27931, maskMove62), (EN.Certificate.SharedKeys.v27961, maskMove88), (EN.Certificate.SharedKeys.v28021, maskMove63), (EN.Certificate.SharedKeys.v28028, maskMove80), (EN.Certificate.SharedKeys.v28070, maskMove64)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex3 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-4529555) 67108864, #[(⟨6, 693, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6828, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05046, maskMove32), (EN.Certificate.SharedKeys.v18068, maskMove93), (EN.Certificate.SharedKeys.v18289, maskMove41), (EN.Certificate.SharedKeys.v22092, maskMove69), (EN.Certificate.SharedKeys.v22250, maskMove42), (EN.Certificate.SharedKeys.v19032, maskMove83), (EN.Certificate.SharedKeys.v19212, maskMove43), (EN.Certificate.SharedKeys.v22726, maskMove70), (EN.Certificate.SharedKeys.v22825, maskMove44), (EN.Certificate.SharedKeys.v24645, maskMove90), (EN.Certificate.SharedKeys.v25655, maskMove45), (EN.Certificate.SharedKeys.v24798, maskMove71), (EN.Certificate.SharedKeys.v25810, maskMove46), (EN.Certificate.SharedKeys.v26078, maskMove84), (EN.Certificate.SharedKeys.v26133, maskMove47), (EN.Certificate.SharedKeys.v26616, maskMove72), (EN.Certificate.SharedKeys.v26682, maskMove48), (EN.Certificate.SharedKeys.v27456, maskMove94), (EN.Certificate.SharedKeys.v27489, maskMove57), (EN.Certificate.SharedKeys.v27509, maskMove77), (EN.Certificate.SharedKeys.v27753, maskMove58), (EN.Certificate.SharedKeys.v27773, maskMove87), (EN.Certificate.SharedKeys.v27804, maskMove59), (EN.Certificate.SharedKeys.v27858, maskMove78), (EN.Certificate.SharedKeys.v27924, maskMove60), (EN.Certificate.SharedKeys.v27780, maskMove92), (EN.Certificate.SharedKeys.v27865, maskMove61), (EN.Certificate.SharedKeys.v27811, maskMove79), (EN.Certificate.SharedKeys.v27931, maskMove62), (EN.Certificate.SharedKeys.v27961, maskMove88), (EN.Certificate.SharedKeys.v28021, maskMove63), (EN.Certificate.SharedKeys.v28028, maskMove80), (EN.Certificate.SharedKeys.v28070, maskMove64)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex4 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-590745) 33554432, #[(⟨6, 693, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6828, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05045, maskMove32), (EN.Certificate.SharedKeys.v18073, maskMove95), (EN.Certificate.SharedKeys.v22104, maskMove49), (EN.Certificate.SharedKeys.v18292, maskMove73), (EN.Certificate.SharedKeys.v22268, maskMove50), (EN.Certificate.SharedKeys.v24635, maskMove85), (EN.Certificate.SharedKeys.v24773, maskMove51), (EN.Certificate.SharedKeys.v25659, maskMove74), (EN.Certificate.SharedKeys.v25828, maskMove52), (EN.Certificate.SharedKeys.v19050, maskMove91), (EN.Certificate.SharedKeys.v22751, maskMove53), (EN.Certificate.SharedKeys.v19223, maskMove75), (EN.Certificate.SharedKeys.v22841, maskMove54), (EN.Certificate.SharedKeys.v26105, maskMove86), (EN.Certificate.SharedKeys.v26649, maskMove55), (EN.Certificate.SharedKeys.v26160, maskMove76), (EN.Certificate.SharedKeys.v26715, maskMove56), (EN.Certificate.SharedKeys.v27456, maskMove94), (EN.Certificate.SharedKeys.v27489, maskMove57), (EN.Certificate.SharedKeys.v27509, maskMove77), (EN.Certificate.SharedKeys.v27753, maskMove58), (EN.Certificate.SharedKeys.v27773, maskMove87), (EN.Certificate.SharedKeys.v27804, maskMove59), (EN.Certificate.SharedKeys.v27858, maskMove78), (EN.Certificate.SharedKeys.v27924, maskMove60), (EN.Certificate.SharedKeys.v27780, maskMove92), (EN.Certificate.SharedKeys.v27865, maskMove61), (EN.Certificate.SharedKeys.v27811, maskMove79), (EN.Certificate.SharedKeys.v27931, maskMove62), (EN.Certificate.SharedKeys.v27961, maskMove88), (EN.Certificate.SharedKeys.v28021, maskMove63), (EN.Certificate.SharedKeys.v28028, maskMove80), (EN.Certificate.SharedKeys.v28070, maskMove64)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex5 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (782589) 33554432, #[(⟨6, 693, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6827, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7100, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43815, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43893, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39538, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44406, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05054, maskMove96), (EN.Certificate.SharedKeys.v16274, maskMove33), (EN.Certificate.SharedKeys.v16930, maskMove34), (EN.Certificate.SharedKeys.v17072, maskMove35), (EN.Certificate.SharedKeys.v18494, maskMove36), (EN.Certificate.SharedKeys.v18042, maskMove37), (EN.Certificate.SharedKeys.v18494, maskMove38), (EN.Certificate.SharedKeys.v21944, maskMove39), (EN.Certificate.SharedKeys.v22570, maskMove40), (EN.Certificate.SharedKeys.v18290, maskMove97), (EN.Certificate.SharedKeys.v22254, maskMove42), (EN.Certificate.SharedKeys.v19215, maskMove43), (EN.Certificate.SharedKeys.v22829, maskMove44), (EN.Certificate.SharedKeys.v25656, maskMove45), (EN.Certificate.SharedKeys.v25813, maskMove46), (EN.Certificate.SharedKeys.v26139, maskMove47), (EN.Certificate.SharedKeys.v26688, maskMove48), (EN.Certificate.SharedKeys.v22095, maskMove49), (EN.Certificate.SharedKeys.v22254, maskMove50), (EN.Certificate.SharedKeys.v24778, maskMove51), (EN.Certificate.SharedKeys.v25813, maskMove52), (EN.Certificate.SharedKeys.v22731, maskMove53), (EN.Certificate.SharedKeys.v22829, maskMove54), (EN.Certificate.SharedKeys.v26622, maskMove55), (EN.Certificate.SharedKeys.v26688, maskMove56), (EN.Certificate.SharedKeys.v27494, maskMove57), (EN.Certificate.SharedKeys.v27754, maskMove58), (EN.Certificate.SharedKeys.v27808, maskMove59), (EN.Certificate.SharedKeys.v27926, maskMove60), (EN.Certificate.SharedKeys.v27860, maskMove61), (EN.Certificate.SharedKeys.v27926, maskMove62), (EN.Certificate.SharedKeys.v28023, maskMove63), (EN.Certificate.SharedKeys.v28071, maskMove64)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (782589) 33554432, #[(⟨6, 693, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2938, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39666, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42222, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44010, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6844, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44405, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05054, maskMove96), (EN.Certificate.SharedKeys.v16274, maskMove33), (EN.Certificate.SharedKeys.v16930, maskMove34), (EN.Certificate.SharedKeys.v17072, maskMove35), (EN.Certificate.SharedKeys.v18494, maskMove36), (EN.Certificate.SharedKeys.v18042, maskMove37), (EN.Certificate.SharedKeys.v18494, maskMove38), (EN.Certificate.SharedKeys.v21944, maskMove39), (EN.Certificate.SharedKeys.v22570, maskMove40), (EN.Certificate.SharedKeys.v18290, maskMove97), (EN.Certificate.SharedKeys.v22254, maskMove42), (EN.Certificate.SharedKeys.v19215, maskMove43), (EN.Certificate.SharedKeys.v22829, maskMove44), (EN.Certificate.SharedKeys.v25656, maskMove45), (EN.Certificate.SharedKeys.v25813, maskMove46), (EN.Certificate.SharedKeys.v26139, maskMove47), (EN.Certificate.SharedKeys.v26688, maskMove48), (EN.Certificate.SharedKeys.v22095, maskMove49), (EN.Certificate.SharedKeys.v22254, maskMove50), (EN.Certificate.SharedKeys.v24778, maskMove51), (EN.Certificate.SharedKeys.v25813, maskMove52), (EN.Certificate.SharedKeys.v22731, maskMove53), (EN.Certificate.SharedKeys.v22829, maskMove54), (EN.Certificate.SharedKeys.v26622, maskMove55), (EN.Certificate.SharedKeys.v26688, maskMove56), (EN.Certificate.SharedKeys.v27494, maskMove57), (EN.Certificate.SharedKeys.v27754, maskMove58), (EN.Certificate.SharedKeys.v27808, maskMove59), (EN.Certificate.SharedKeys.v27926, maskMove60), (EN.Certificate.SharedKeys.v27860, maskMove61), (EN.Certificate.SharedKeys.v27926, maskMove62), (EN.Certificate.SharedKeys.v28023, maskMove63), (EN.Certificate.SharedKeys.v28071, maskMove64)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-261057) 33554432, #[(⟨6, 693, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2922, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39659, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43893, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44010, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44011, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42218, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44415, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05053, maskMove96), (EN.Certificate.SharedKeys.v16873, maskMove81), (EN.Certificate.SharedKeys.v17072, maskMove35), (EN.Certificate.SharedKeys.v18042, maskMove66), (EN.Certificate.SharedKeys.v18494, maskMove36), (EN.Certificate.SharedKeys.v21814, maskMove82), (EN.Certificate.SharedKeys.v21944, maskMove39), (EN.Certificate.SharedKeys.v21944, maskMove68), (EN.Certificate.SharedKeys.v22570, maskMove40), (EN.Certificate.SharedKeys.v19036, maskMove83), (EN.Certificate.SharedKeys.v19215, maskMove43), (EN.Certificate.SharedKeys.v22731, maskMove70), (EN.Certificate.SharedKeys.v22829, maskMove44), (EN.Certificate.SharedKeys.v26084, maskMove84), (EN.Certificate.SharedKeys.v26139, maskMove47), (EN.Certificate.SharedKeys.v26622, maskMove72), (EN.Certificate.SharedKeys.v26688, maskMove48), (EN.Certificate.SharedKeys.v24639, maskMove85), (EN.Certificate.SharedKeys.v24778, maskMove51), (EN.Certificate.SharedKeys.v25656, maskMove74), (EN.Certificate.SharedKeys.v25813, maskMove52), (EN.Certificate.SharedKeys.v26084, maskMove86), (EN.Certificate.SharedKeys.v26622, maskMove55), (EN.Certificate.SharedKeys.v26139, maskMove76), (EN.Certificate.SharedKeys.v26688, maskMove56), (EN.Certificate.SharedKeys.v27777, maskMove87), (EN.Certificate.SharedKeys.v27808, maskMove59), (EN.Certificate.SharedKeys.v27860, maskMove78), (EN.Certificate.SharedKeys.v27926, maskMove60), (EN.Certificate.SharedKeys.v27962, maskMove88), (EN.Certificate.SharedKeys.v28023, maskMove63), (EN.Certificate.SharedKeys.v28023, maskMove80), (EN.Certificate.SharedKeys.v28071, maskMove64)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex2 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-261057) 33554432, #[(⟨6, 693, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2922, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39659, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43893, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44010, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44011, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7092, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44415, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05053, maskMove96), (EN.Certificate.SharedKeys.v16873, maskMove81), (EN.Certificate.SharedKeys.v17072, maskMove35), (EN.Certificate.SharedKeys.v18042, maskMove66), (EN.Certificate.SharedKeys.v18494, maskMove36), (EN.Certificate.SharedKeys.v21814, maskMove82), (EN.Certificate.SharedKeys.v21944, maskMove39), (EN.Certificate.SharedKeys.v21944, maskMove68), (EN.Certificate.SharedKeys.v22570, maskMove40), (EN.Certificate.SharedKeys.v19036, maskMove83), (EN.Certificate.SharedKeys.v19215, maskMove43), (EN.Certificate.SharedKeys.v22731, maskMove70), (EN.Certificate.SharedKeys.v22829, maskMove44), (EN.Certificate.SharedKeys.v26084, maskMove84), (EN.Certificate.SharedKeys.v26139, maskMove47), (EN.Certificate.SharedKeys.v26622, maskMove72), (EN.Certificate.SharedKeys.v26688, maskMove48), (EN.Certificate.SharedKeys.v24639, maskMove85), (EN.Certificate.SharedKeys.v24778, maskMove51), (EN.Certificate.SharedKeys.v25656, maskMove74), (EN.Certificate.SharedKeys.v25813, maskMove52), (EN.Certificate.SharedKeys.v26084, maskMove86), (EN.Certificate.SharedKeys.v26622, maskMove55), (EN.Certificate.SharedKeys.v26139, maskMove76), (EN.Certificate.SharedKeys.v26688, maskMove56), (EN.Certificate.SharedKeys.v27777, maskMove87), (EN.Certificate.SharedKeys.v27808, maskMove59), (EN.Certificate.SharedKeys.v27860, maskMove78), (EN.Certificate.SharedKeys.v27926, maskMove60), (EN.Certificate.SharedKeys.v27962, maskMove88), (EN.Certificate.SharedKeys.v28023, maskMove63), (EN.Certificate.SharedKeys.v28023, maskMove80), (EN.Certificate.SharedKeys.v28071, maskMove64)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-1170629) 33554432, #[(⟨6, 693, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6828, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44403, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44405, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44406, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44407, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44412, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44415, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05052, maskMove96), (EN.Certificate.SharedKeys.v18069, maskMove93), (EN.Certificate.SharedKeys.v18290, maskMove97), (EN.Certificate.SharedKeys.v22095, maskMove69), (EN.Certificate.SharedKeys.v22254, maskMove42), (EN.Certificate.SharedKeys.v19036, maskMove83), (EN.Certificate.SharedKeys.v19215, maskMove43), (EN.Certificate.SharedKeys.v22731, maskMove70), (EN.Certificate.SharedKeys.v22829, maskMove44), (EN.Certificate.SharedKeys.v24639, maskMove90), (EN.Certificate.SharedKeys.v25656, maskMove45), (EN.Certificate.SharedKeys.v24778, maskMove71), (EN.Certificate.SharedKeys.v25813, maskMove46), (EN.Certificate.SharedKeys.v26084, maskMove84), (EN.Certificate.SharedKeys.v26139, maskMove47), (EN.Certificate.SharedKeys.v26622, maskMove72), (EN.Certificate.SharedKeys.v26688, maskMove48), (EN.Certificate.SharedKeys.v27460, maskMove94), (EN.Certificate.SharedKeys.v27494, maskMove57), (EN.Certificate.SharedKeys.v27494, maskMove77), (EN.Certificate.SharedKeys.v27754, maskMove58), (EN.Certificate.SharedKeys.v27777, maskMove87), (EN.Certificate.SharedKeys.v27808, maskMove59), (EN.Certificate.SharedKeys.v27860, maskMove78), (EN.Certificate.SharedKeys.v27926, maskMove60), (EN.Certificate.SharedKeys.v27777, maskMove98), (EN.Certificate.SharedKeys.v27860, maskMove61), (EN.Certificate.SharedKeys.v27808, maskMove99), (EN.Certificate.SharedKeys.v27926, maskMove62), (EN.Certificate.SharedKeys.v27962, maskMove88), (EN.Certificate.SharedKeys.v28023, maskMove63), (EN.Certificate.SharedKeys.v28023, maskMove80), (EN.Certificate.SharedKeys.v28071, maskMove64)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04816
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04832

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 4
  source := 693
  destination := 693
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 5
  source := 526677
  destination := 6828
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 526709
  destination := 6844
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 527701
  destination := 39538
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 527733
  destination := 39542
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 543061
  destination := 7092
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 543093
  destination := 7100
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 544085
  destination := 39666
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 544117
  destination := 39670
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 657749
  destination := 42218
  witness := ⟨#[2, 0, 6, 1, 4, 5, 3], #[1, 3, 0, 6, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 657781
  destination := 43815
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 658773
  destination := 42222
  witness := ⟨#[2, 0, 6, 1, 4, 5, 3], #[1, 3, 0, 6, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 658805
  destination := 43879
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 674133
  destination := 43892
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 674165
  destination := 43893
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 675157
  destination := 44010
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 675189
  destination := 44011
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1575253
  destination := 44340
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1575285
  destination := 44341
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1576277
  destination := 44341
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1576309
  destination := 44403
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1591637
  destination := 44404
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1591669
  destination := 44405
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1592661
  destination := 44406
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1592693
  destination := 44407
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1706325
  destination := 44404
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1706357
  destination := 44406
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1707349
  destination := 44405
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1707381
  destination := 44407
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1722709
  destination := 44412
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1722741
  destination := 44413
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1723733
  destination := 44413
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1723765
  destination := 44415
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 3
  source := 62
  destination := 62
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 4
  source := 126
  destination := 126
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 4
  source := 382
  destination := 254
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 4
  source := 2174
  destination := 701
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 4
  source := 2430
  destination := 766
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 4
  source := 8318
  destination := 701
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 4
  source := 8574
  destination := 766
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 4
  source := 10366
  destination := 1751
  witness := ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 4
  source := 10622
  destination := 1789
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 4
  source := 16510
  destination := 926
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 4
  source := 16766
  destination := 958
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 4
  source := 18558
  destination := 1885
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 4
  source := 18814
  destination := 1917
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 4
  source := 24702
  destination := 1885
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 4
  source := 24958
  destination := 1917
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 4
  source := 26750
  destination := 2013
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 4
  source := 27006
  destination := 2015
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 4
  source := 8302
  destination := 693
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 4
  source := 8558
  destination := 762
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 4
  source := 10350
  destination := 954
  witness := ⟨#[2, 4, 0, 1, 3, 5], #[2, 3, 0, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 4
  source := 10606
  destination := 1788
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 4
  source := 24686
  destination := 1884
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 24942
  destination := 1916
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 4
  source := 26734
  destination := 2012
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 4
  source := 26990
  destination := 2014
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 366
  destination := 246
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 2414
  destination := 762
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 16750
  destination := 956
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 18798
  destination := 1916
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 2158
  destination := 693
  witness := ⟨#[1, 3, 0, 2, 4, 5], #[2, 0, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 18542
  destination := 1884
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 16494
  destination := 922
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 693
  destination := 693
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 2421
  destination := 2421
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 3445
  destination := 2925
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 18805
  destination := 2938
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 19829
  destination := 6893
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 133493
  destination := 6827
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 134517
  destination := 6893
  witness := ⟨#[1, 0, 4, 2, 6, 5, 3], #[1, 0, 3, 6, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 149877
  destination := 39533
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 150901
  destination := 39659
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 526709
  destination := 6844
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1050997
  destination := 39538
  witness := ⟨#[2, 0, 5, 1, 6, 3, 4], #[1, 3, 0, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1052021
  destination := 39542
  witness := ⟨#[2, 0, 5, 1, 6, 4, 3], #[1, 3, 0, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1067381
  destination := 42222
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1068405
  destination := 43879
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1182069
  destination := 39666
  witness := ⟨#[2, 0, 5, 1, 6, 4, 3], #[1, 3, 0, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1183093
  destination := 39670
  witness := ⟨#[2, 0, 5, 1, 6, 4, 3], #[1, 3, 0, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 1198453
  destination := 44010
  witness := ⟨#[2, 0, 4, 3, 6, 5, 1], #[1, 6, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 1199477
  destination := 44011
  witness := ⟨#[2, 0, 4, 3, 6, 5, 1], #[1, 6, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 3413
  destination := 2421
  witness := ⟨#[1, 0, 3, 2, 5, 4, 6], #[1, 0, 3, 2, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 19797
  destination := 6827
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 134485
  destination := 2938
  witness := ⟨#[2, 0, 4, 1, 6, 3, 5], #[1, 3, 0, 5, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 150869
  destination := 39533
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1051989
  destination := 6844
  witness := ⟨#[3, 0, 4, 2, 6, 1, 5], #[1, 5, 3, 0, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1068373
  destination := 43815
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 1183061
  destination := 7100
  witness := ⟨#[3, 0, 5, 1, 6, 2, 4], #[1, 3, 5, 0, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 1199445
  destination := 43893
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 18773
  destination := 2922
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 149845
  destination := 39525
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 1067349
  destination := 42218
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 1198421
  destination := 43892
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 133461
  destination := 2922
  witness := ⟨#[2, 1, 4, 0, 5, 3, 6], #[3, 1, 0, 5, 2, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 657749
  destination := 42218
  witness := ⟨#[2, 1, 6, 0, 3, 5, 4], #[3, 1, 0, 4, 6, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 1182037
  destination := 7092
  witness := ⟨#[3, 0, 5, 1, 6, 2, 4], #[1, 3, 5, 0, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 1050965
  destination := 6828
  witness := ⟨#[3, 0, 4, 2, 6, 1, 5], #[1, 5, 3, 0, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 2
  source := 30
  destination := 30
  witness := ⟨#[2, 3, 0, 1], #[2, 3, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 3
  source := 118
  destination := 62
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 3
  source := 126
  destination := 126
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 3
  source := 374
  destination := 221
  witness := ⟨#[3, 1, 0, 2, 4], #[2, 1, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 3
  source := 382
  destination := 254
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 3
  source := 630
  destination := 221
  witness := ⟨#[2, 0, 3, 1, 4], #[1, 3, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 3
  source := 638
  destination := 254
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 3
  source := 886
  destination := 254
  witness := ⟨#[4, 3, 0, 1, 2], #[2, 3, 4, 1, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 3
  source := 894
  destination := 495
  witness := ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 3
  source := 318
  destination := 221
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 3
  source := 574
  destination := 221
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 3
  source := 830
  destination := 254
  witness := ⟨#[2, 4, 0, 1, 3], #[2, 3, 0, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-1170629) 33554432, #[(⟨6, 693, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6828, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44403, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44405, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44406, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44407, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44412, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44415, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05052, maskMove0), (EN.Certificate.SharedKeys.v18069, maskMove1), (EN.Certificate.SharedKeys.v18290, maskMove2), (EN.Certificate.SharedKeys.v22095, maskMove3), (EN.Certificate.SharedKeys.v22254, maskMove4), (EN.Certificate.SharedKeys.v19036, maskMove5), (EN.Certificate.SharedKeys.v19215, maskMove6), (EN.Certificate.SharedKeys.v22731, maskMove7), (EN.Certificate.SharedKeys.v22829, maskMove8), (EN.Certificate.SharedKeys.v24639, maskMove9), (EN.Certificate.SharedKeys.v25656, maskMove10), (EN.Certificate.SharedKeys.v24778, maskMove11), (EN.Certificate.SharedKeys.v25813, maskMove12), (EN.Certificate.SharedKeys.v26084, maskMove13), (EN.Certificate.SharedKeys.v26139, maskMove14), (EN.Certificate.SharedKeys.v26622, maskMove15), (EN.Certificate.SharedKeys.v26688, maskMove16), (EN.Certificate.SharedKeys.v27460, maskMove17), (EN.Certificate.SharedKeys.v27494, maskMove18), (EN.Certificate.SharedKeys.v27494, maskMove19), (EN.Certificate.SharedKeys.v27754, maskMove20), (EN.Certificate.SharedKeys.v27777, maskMove21), (EN.Certificate.SharedKeys.v27808, maskMove22), (EN.Certificate.SharedKeys.v27860, maskMove23), (EN.Certificate.SharedKeys.v27926, maskMove24), (EN.Certificate.SharedKeys.v27777, maskMove25), (EN.Certificate.SharedKeys.v27860, maskMove26), (EN.Certificate.SharedKeys.v27808, maskMove27), (EN.Certificate.SharedKeys.v27926, maskMove28), (EN.Certificate.SharedKeys.v27962, maskMove29), (EN.Certificate.SharedKeys.v28023, maskMove30), (EN.Certificate.SharedKeys.v28023, maskMove31), (EN.Certificate.SharedKeys.v28071, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex4 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 4), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-1363267) 67108864, #[(⟨5, 62, 3, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 62, 3, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 126, 3, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 254, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 4, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 4, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 926, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 4, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 4, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 8, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01405, maskMove33), (EN.Certificate.SharedKeys.v04112, maskMove34), (EN.Certificate.SharedKeys.v04356, maskMove35), (EN.Certificate.SharedKeys.v05626, maskMove36), (EN.Certificate.SharedKeys.v06749, maskMove37), (EN.Certificate.SharedKeys.v05642, maskMove38), (EN.Certificate.SharedKeys.v06757, maskMove39), (EN.Certificate.SharedKeys.v08435, maskMove40), (EN.Certificate.SharedKeys.v09293, maskMove41), (EN.Certificate.SharedKeys.v07234, maskMove42), (EN.Certificate.SharedKeys.v07769, maskMove43), (EN.Certificate.SharedKeys.v09969, maskMove44), (EN.Certificate.SharedKeys.v10609, maskMove45), (EN.Certificate.SharedKeys.v09977, maskMove46), (EN.Certificate.SharedKeys.v10617, maskMove47), (EN.Certificate.SharedKeys.v11060, maskMove48), (EN.Certificate.SharedKeys.v11463, maskMove49)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 4), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-577613) 8388608, #[(⟨5, 62, 3, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 62, 3, 4, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 693, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 954, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1788, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1884, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 4, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 4, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2012, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 8, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 8, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01393, maskMove33), (EN.Certificate.SharedKeys.v05060, maskMove50), (EN.Certificate.SharedKeys.v05642, maskMove38), (EN.Certificate.SharedKeys.v06323, maskMove51), (EN.Certificate.SharedKeys.v06757, maskMove39), (EN.Certificate.SharedKeys.v07467, maskMove52), (EN.Certificate.SharedKeys.v08435, maskMove40), (EN.Certificate.SharedKeys.v09137, maskMove53), (EN.Certificate.SharedKeys.v09293, maskMove41), (EN.Certificate.SharedKeys.v09777, maskMove54), (EN.Certificate.SharedKeys.v09977, maskMove46), (EN.Certificate.SharedKeys.v10336, maskMove55), (EN.Certificate.SharedKeys.v10617, maskMove47), (EN.Certificate.SharedKeys.v10969, maskMove56), (EN.Certificate.SharedKeys.v11060, maskMove48), (EN.Certificate.SharedKeys.v11238, maskMove57), (EN.Certificate.SharedKeys.v11463, maskMove49)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 4), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-4037765) 67108864, #[(⟨5, 62, 3, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 62, 3, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 246, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 254, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 4, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 956, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 4, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 3, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 8, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 8, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01400, maskMove33), (EN.Certificate.SharedKeys.v04241, maskMove58), (EN.Certificate.SharedKeys.v04356, maskMove35), (EN.Certificate.SharedKeys.v06307, maskMove59), (EN.Certificate.SharedKeys.v06749, maskMove37), (EN.Certificate.SharedKeys.v06323, maskMove51), (EN.Certificate.SharedKeys.v06757, maskMove39), (EN.Certificate.SharedKeys.v09137, maskMove53), (EN.Certificate.SharedKeys.v09293, maskMove41), (EN.Certificate.SharedKeys.v07582, maskMove60), (EN.Certificate.SharedKeys.v07769, maskMove43), (EN.Certificate.SharedKeys.v10327, maskMove61), (EN.Certificate.SharedKeys.v10609, maskMove45), (EN.Certificate.SharedKeys.v10336, maskMove55), (EN.Certificate.SharedKeys.v10617, maskMove47), (EN.Certificate.SharedKeys.v11238, maskMove57), (EN.Certificate.SharedKeys.v11463, maskMove49)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 4), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (600975) 16777216, #[(⟨5, 62, 3, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 62, 3, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 693, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 4, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 954, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 4, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1884, 3, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2012, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 3, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 8, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 8, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01396, maskMove33), (EN.Certificate.SharedKeys.v05034, maskMove62), (EN.Certificate.SharedKeys.v05626, maskMove36), (EN.Certificate.SharedKeys.v06307, maskMove59), (EN.Certificate.SharedKeys.v06749, maskMove37), (EN.Certificate.SharedKeys.v07467, maskMove52), (EN.Certificate.SharedKeys.v08435, maskMove40), (EN.Certificate.SharedKeys.v09137, maskMove53), (EN.Certificate.SharedKeys.v09293, maskMove41), (EN.Certificate.SharedKeys.v09771, maskMove63), (EN.Certificate.SharedKeys.v09969, maskMove44), (EN.Certificate.SharedKeys.v10327, maskMove61), (EN.Certificate.SharedKeys.v10609, maskMove45), (EN.Certificate.SharedKeys.v10969, maskMove56), (EN.Certificate.SharedKeys.v11060, maskMove48), (EN.Certificate.SharedKeys.v11238, maskMove57), (EN.Certificate.SharedKeys.v11463, maskMove49)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨62, (0, 4), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-2884873) 33554432, #[(⟨5, 62, 3, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 62, 3, 4, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 922, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 926, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1884, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 4, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 956, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 4, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1884, 3, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2012, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 3, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2014, 8, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 8, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01392, maskMove33), (EN.Certificate.SharedKeys.v07025, maskMove64), (EN.Certificate.SharedKeys.v07234, maskMove42), (EN.Certificate.SharedKeys.v07582, maskMove60), (EN.Certificate.SharedKeys.v07769, maskMove43), (EN.Certificate.SharedKeys.v09771, maskMove63), (EN.Certificate.SharedKeys.v09969, maskMove44), (EN.Certificate.SharedKeys.v10327, maskMove61), (EN.Certificate.SharedKeys.v10609, maskMove45), (EN.Certificate.SharedKeys.v09777, maskMove54), (EN.Certificate.SharedKeys.v09977, maskMove46), (EN.Certificate.SharedKeys.v10336, maskMove55), (EN.Certificate.SharedKeys.v10617, maskMove47), (EN.Certificate.SharedKeys.v10969, maskMove56), (EN.Certificate.SharedKeys.v11060, maskMove48), (EN.Certificate.SharedKeys.v11238, maskMove57), (EN.Certificate.SharedKeys.v11463, maskMove49)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-2468505) 67108864, #[(⟨6, 693, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05061, maskMove65), (EN.Certificate.SharedKeys.v16275, maskMove66), (EN.Certificate.SharedKeys.v16931, maskMove67), (EN.Certificate.SharedKeys.v17071, maskMove68), (EN.Certificate.SharedKeys.v18496, maskMove69), (EN.Certificate.SharedKeys.v18043, maskMove70), (EN.Certificate.SharedKeys.v18508, maskMove71), (EN.Certificate.SharedKeys.v21945, maskMove72), (EN.Certificate.SharedKeys.v22573, maskMove73), (EN.Certificate.SharedKeys.v18291, maskMove74), (EN.Certificate.SharedKeys.v22252, maskMove4), (EN.Certificate.SharedKeys.v19214, maskMove6), (EN.Certificate.SharedKeys.v22827, maskMove8), (EN.Certificate.SharedKeys.v25658, maskMove10), (EN.Certificate.SharedKeys.v25816, maskMove12), (EN.Certificate.SharedKeys.v26138, maskMove14), (EN.Certificate.SharedKeys.v26689, maskMove16), (EN.Certificate.SharedKeys.v22102, maskMove75), (EN.Certificate.SharedKeys.v22263, maskMove76), (EN.Certificate.SharedKeys.v24777, maskMove77), (EN.Certificate.SharedKeys.v25831, maskMove78), (EN.Certificate.SharedKeys.v22746, maskMove79), (EN.Certificate.SharedKeys.v22838, maskMove80), (EN.Certificate.SharedKeys.v26650, maskMove81), (EN.Certificate.SharedKeys.v26716, maskMove82), (EN.Certificate.SharedKeys.v27493, maskMove18), (EN.Certificate.SharedKeys.v27755, maskMove20), (EN.Certificate.SharedKeys.v27807, maskMove22), (EN.Certificate.SharedKeys.v27927, maskMove24), (EN.Certificate.SharedKeys.v27866, maskMove26), (EN.Certificate.SharedKeys.v27932, maskMove28), (EN.Certificate.SharedKeys.v28024, maskMove30), (EN.Certificate.SharedKeys.v28072, maskMove32)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (2472673) 33554432, #[(⟨6, 693, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05060, maskMove65), (EN.Certificate.SharedKeys.v16280, maskMove83), (EN.Certificate.SharedKeys.v16931, maskMove67), (EN.Certificate.SharedKeys.v18050, maskMove84), (EN.Certificate.SharedKeys.v18496, maskMove69), (EN.Certificate.SharedKeys.v17078, maskMove85), (EN.Certificate.SharedKeys.v18508, maskMove71), (EN.Certificate.SharedKeys.v21952, maskMove86), (EN.Certificate.SharedKeys.v22573, maskMove73), (EN.Certificate.SharedKeys.v22094, maskMove3), (EN.Certificate.SharedKeys.v22252, maskMove4), (EN.Certificate.SharedKeys.v22729, maskMove7), (EN.Certificate.SharedKeys.v22827, maskMove8), (EN.Certificate.SharedKeys.v24796, maskMove11), (EN.Certificate.SharedKeys.v25816, maskMove12), (EN.Certificate.SharedKeys.v26623, maskMove15), (EN.Certificate.SharedKeys.v26689, maskMove16), (EN.Certificate.SharedKeys.v18295, maskMove87), (EN.Certificate.SharedKeys.v22263, maskMove76), (EN.Certificate.SharedKeys.v25662, maskMove88), (EN.Certificate.SharedKeys.v25831, maskMove78), (EN.Certificate.SharedKeys.v19222, maskMove89), (EN.Certificate.SharedKeys.v22838, maskMove80), (EN.Certificate.SharedKeys.v26159, maskMove90), (EN.Certificate.SharedKeys.v26716, maskMove82), (EN.Certificate.SharedKeys.v27508, maskMove19), (EN.Certificate.SharedKeys.v27755, maskMove20), (EN.Certificate.SharedKeys.v27861, maskMove23), (EN.Certificate.SharedKeys.v27927, maskMove24), (EN.Certificate.SharedKeys.v27812, maskMove27), (EN.Certificate.SharedKeys.v27932, maskMove28), (EN.Certificate.SharedKeys.v28029, maskMove31), (EN.Certificate.SharedKeys.v28072, maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-903713) 33554432, #[(⟨6, 693, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2922, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05059, maskMove65), (EN.Certificate.SharedKeys.v16869, maskMove91), (EN.Certificate.SharedKeys.v17071, maskMove68), (EN.Certificate.SharedKeys.v18050, maskMove84), (EN.Certificate.SharedKeys.v18496, maskMove69), (EN.Certificate.SharedKeys.v21815, maskMove92), (EN.Certificate.SharedKeys.v21945, maskMove72), (EN.Certificate.SharedKeys.v21952, maskMove86), (EN.Certificate.SharedKeys.v22573, maskMove73), (EN.Certificate.SharedKeys.v19035, maskMove5), (EN.Certificate.SharedKeys.v19214, maskMove6), (EN.Certificate.SharedKeys.v22729, maskMove7), (EN.Certificate.SharedKeys.v22827, maskMove8), (EN.Certificate.SharedKeys.v26083, maskMove13), (EN.Certificate.SharedKeys.v26138, maskMove14), (EN.Certificate.SharedKeys.v26623, maskMove15), (EN.Certificate.SharedKeys.v26689, maskMove16), (EN.Certificate.SharedKeys.v24638, maskMove93), (EN.Certificate.SharedKeys.v24777, maskMove77), (EN.Certificate.SharedKeys.v25662, maskMove88), (EN.Certificate.SharedKeys.v25831, maskMove78), (EN.Certificate.SharedKeys.v26104, maskMove94), (EN.Certificate.SharedKeys.v26650, maskMove81), (EN.Certificate.SharedKeys.v26159, maskMove90), (EN.Certificate.SharedKeys.v26716, maskMove82), (EN.Certificate.SharedKeys.v27776, maskMove21), (EN.Certificate.SharedKeys.v27807, maskMove22), (EN.Certificate.SharedKeys.v27861, maskMove23), (EN.Certificate.SharedKeys.v27927, maskMove24), (EN.Certificate.SharedKeys.v27963, maskMove29), (EN.Certificate.SharedKeys.v28024, maskMove30), (EN.Certificate.SharedKeys.v28029, maskMove31), (EN.Certificate.SharedKeys.v28072, maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex2 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-9272793) 67108864, #[(⟨6, 693, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2922, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05058, maskMove65), (EN.Certificate.SharedKeys.v16870, maskMove95), (EN.Certificate.SharedKeys.v18043, maskMove70), (EN.Certificate.SharedKeys.v17078, maskMove85), (EN.Certificate.SharedKeys.v18508, maskMove71), (EN.Certificate.SharedKeys.v21815, maskMove92), (EN.Certificate.SharedKeys.v21945, maskMove72), (EN.Certificate.SharedKeys.v21952, maskMove86), (EN.Certificate.SharedKeys.v22573, maskMove73), (EN.Certificate.SharedKeys.v24643, maskMove96), (EN.Certificate.SharedKeys.v25658, maskMove10), (EN.Certificate.SharedKeys.v24796, maskMove11), (EN.Certificate.SharedKeys.v25816, maskMove12), (EN.Certificate.SharedKeys.v26083, maskMove13), (EN.Certificate.SharedKeys.v26138, maskMove14), (EN.Certificate.SharedKeys.v26623, maskMove15), (EN.Certificate.SharedKeys.v26689, maskMove16), (EN.Certificate.SharedKeys.v19048, maskMove97), (EN.Certificate.SharedKeys.v22746, maskMove79), (EN.Certificate.SharedKeys.v19222, maskMove89), (EN.Certificate.SharedKeys.v22838, maskMove80), (EN.Certificate.SharedKeys.v26104, maskMove94), (EN.Certificate.SharedKeys.v26650, maskMove81), (EN.Certificate.SharedKeys.v26159, maskMove90), (EN.Certificate.SharedKeys.v26716, maskMove82), (EN.Certificate.SharedKeys.v27781, maskMove25), (EN.Certificate.SharedKeys.v27866, maskMove26), (EN.Certificate.SharedKeys.v27812, maskMove27), (EN.Certificate.SharedKeys.v27932, maskMove28), (EN.Certificate.SharedKeys.v27963, maskMove29), (EN.Certificate.SharedKeys.v28024, maskMove30), (EN.Certificate.SharedKeys.v28029, maskMove31), (EN.Certificate.SharedKeys.v28072, maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex3 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-19988265) 67108864, #[(⟨6, 693, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6828, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05057, maskMove65), (EN.Certificate.SharedKeys.v18072, maskMove1), (EN.Certificate.SharedKeys.v18291, maskMove74), (EN.Certificate.SharedKeys.v22094, maskMove3), (EN.Certificate.SharedKeys.v22252, maskMove4), (EN.Certificate.SharedKeys.v19035, maskMove5), (EN.Certificate.SharedKeys.v19214, maskMove6), (EN.Certificate.SharedKeys.v22729, maskMove7), (EN.Certificate.SharedKeys.v22827, maskMove8), (EN.Certificate.SharedKeys.v24643, maskMove96), (EN.Certificate.SharedKeys.v25658, maskMove10), (EN.Certificate.SharedKeys.v24796, maskMove11), (EN.Certificate.SharedKeys.v25816, maskMove12), (EN.Certificate.SharedKeys.v26083, maskMove13), (EN.Certificate.SharedKeys.v26138, maskMove14), (EN.Certificate.SharedKeys.v26623, maskMove15), (EN.Certificate.SharedKeys.v26689, maskMove16), (EN.Certificate.SharedKeys.v27459, maskMove17), (EN.Certificate.SharedKeys.v27493, maskMove18), (EN.Certificate.SharedKeys.v27508, maskMove19), (EN.Certificate.SharedKeys.v27755, maskMove20), (EN.Certificate.SharedKeys.v27776, maskMove21), (EN.Certificate.SharedKeys.v27807, maskMove22), (EN.Certificate.SharedKeys.v27861, maskMove23), (EN.Certificate.SharedKeys.v27927, maskMove24), (EN.Certificate.SharedKeys.v27781, maskMove25), (EN.Certificate.SharedKeys.v27866, maskMove26), (EN.Certificate.SharedKeys.v27812, maskMove27), (EN.Certificate.SharedKeys.v27932, maskMove28), (EN.Certificate.SharedKeys.v27963, maskMove29), (EN.Certificate.SharedKeys.v28024, maskMove30), (EN.Certificate.SharedKeys.v28029, maskMove31), (EN.Certificate.SharedKeys.v28072, maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex4 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨693, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-1149883) 67108864, #[(⟨6, 693, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6828, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05056, maskMove65), (EN.Certificate.SharedKeys.v18076, maskMove98), (EN.Certificate.SharedKeys.v22102, maskMove75), (EN.Certificate.SharedKeys.v18295, maskMove87), (EN.Certificate.SharedKeys.v22263, maskMove76), (EN.Certificate.SharedKeys.v24638, maskMove93), (EN.Certificate.SharedKeys.v24777, maskMove77), (EN.Certificate.SharedKeys.v25662, maskMove88), (EN.Certificate.SharedKeys.v25831, maskMove78), (EN.Certificate.SharedKeys.v19048, maskMove97), (EN.Certificate.SharedKeys.v22746, maskMove79), (EN.Certificate.SharedKeys.v19222, maskMove89), (EN.Certificate.SharedKeys.v22838, maskMove80), (EN.Certificate.SharedKeys.v26104, maskMove94), (EN.Certificate.SharedKeys.v26650, maskMove81), (EN.Certificate.SharedKeys.v26159, maskMove90), (EN.Certificate.SharedKeys.v26716, maskMove82), (EN.Certificate.SharedKeys.v27459, maskMove17), (EN.Certificate.SharedKeys.v27493, maskMove18), (EN.Certificate.SharedKeys.v27508, maskMove19), (EN.Certificate.SharedKeys.v27755, maskMove20), (EN.Certificate.SharedKeys.v27776, maskMove21), (EN.Certificate.SharedKeys.v27807, maskMove22), (EN.Certificate.SharedKeys.v27861, maskMove23), (EN.Certificate.SharedKeys.v27927, maskMove24), (EN.Certificate.SharedKeys.v27781, maskMove25), (EN.Certificate.SharedKeys.v27866, maskMove26), (EN.Certificate.SharedKeys.v27812, maskMove27), (EN.Certificate.SharedKeys.v27932, maskMove28), (EN.Certificate.SharedKeys.v27963, maskMove29), (EN.Certificate.SharedKeys.v28024, maskMove30), (EN.Certificate.SharedKeys.v28029, maskMove31), (EN.Certificate.SharedKeys.v28072, maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex5 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 2 ⟨30, (0, 2), (0, 2), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-1625609) 67108864, #[(⟨4, 30, 1, 1, #[0, 1, 0, 1]⟩, 1), (⟨4, 30, 1, 1, #[0, 1, 0, 2]⟩, -1), (⟨5, 62, 4, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 7, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 126, 1, 1, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 254, 3, 3, #[0, 1, 0, 1, 0]⟩, -2), (⟨5, 221, 2, 2, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00481, maskMove99), (EN.Certificate.SharedKeys.v01426, maskMove100), (EN.Certificate.SharedKeys.v01702, maskMove101), (EN.Certificate.SharedKeys.v02633, maskMove102), (EN.Certificate.SharedKeys.v03100, maskMove103), (EN.Certificate.SharedKeys.v02784, maskMove104), (EN.Certificate.SharedKeys.v03227, maskMove105), (EN.Certificate.SharedKeys.v03227, maskMove106), (EN.Certificate.SharedKeys.v03609, maskMove107)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 2 ⟨30, (0, 2), (0, 2), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-1625609) 67108864, #[(⟨4, 30, 1, 1, #[0, 1, 0, 1]⟩, 1), (⟨4, 30, 1, 1, #[0, 1, 0, 2]⟩, -1), (⟨5, 62, 4, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 7, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 254, 3, 3, #[0, 1, 0, 1, 0]⟩, -2), (⟨5, 126, 1, 1, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 1, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00481, maskMove99), (EN.Certificate.SharedKeys.v01426, maskMove100), (EN.Certificate.SharedKeys.v01702, maskMove101), (EN.Certificate.SharedKeys.v02633, maskMove102), (EN.Certificate.SharedKeys.v03100, maskMove103), (EN.Certificate.SharedKeys.v02784, maskMove104), (EN.Certificate.SharedKeys.v03227, maskMove105), (EN.Certificate.SharedKeys.v03227, maskMove106), (EN.Certificate.SharedKeys.v03609, maskMove107)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 2 ⟨30, (0, 2), (0, 2), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-1070507) 67108864, #[(⟨4, 30, 1, 1, #[0, 1, 0, 1]⟩, 1), (⟨4, 30, 1, 1, #[0, 1, 1, 1]⟩, -1), (⟨5, 62, 1, 1, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 126, 1, 1, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 2, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 254, 3, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 221, 0, 0, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 1, 0, 0, 1]⟩, -2), (⟨5, 495, 5, 5, #[0, 0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00483, maskMove99), (EN.Certificate.SharedKeys.v01284, maskMove33), (EN.Certificate.SharedKeys.v01702, maskMove101), (EN.Certificate.SharedKeys.v02558, maskMove108), (EN.Certificate.SharedKeys.v03100, maskMove103), (EN.Certificate.SharedKeys.v02633, maskMove109), (EN.Certificate.SharedKeys.v03227, maskMove105), (EN.Certificate.SharedKeys.v03100, maskMove110), (EN.Certificate.SharedKeys.v03609, maskMove107)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 2 ⟨30, (0, 2), (0, 2), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-1070507) 67108864, #[(⟨4, 30, 1, 1, #[0, 1, 0, 1]⟩, 1), (⟨4, 30, 1, 1, #[0, 1, 1, 1]⟩, -1), (⟨5, 62, 1, 1, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 126, 1, 1, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 254, 3, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 221, 0, 0, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 254, 1, 1, #[0, 1, 0, 0, 1]⟩, -2), (⟨5, 495, 5, 5, #[0, 0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00483, maskMove99), (EN.Certificate.SharedKeys.v01284, maskMove33), (EN.Certificate.SharedKeys.v01702, maskMove101), (EN.Certificate.SharedKeys.v02558, maskMove108), (EN.Certificate.SharedKeys.v03100, maskMove103), (EN.Certificate.SharedKeys.v02633, maskMove109), (EN.Certificate.SharedKeys.v03227, maskMove105), (EN.Certificate.SharedKeys.v03100, maskMove110), (EN.Certificate.SharedKeys.v03609, maskMove107)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04832
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04848

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 3
  source := 62
  destination := 62
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 4
  source := 8302
  destination := 693
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 8318
  destination := 701
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 4
  source := 8558
  destination := 762
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 4
  source := 8574
  destination := 766
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 4
  source := 10350
  destination := 954
  witness := ⟨#[2, 4, 0, 1, 3, 5], #[2, 3, 0, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 10366
  destination := 1751
  witness := ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 4
  source := 10606
  destination := 1788
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 4
  source := 10622
  destination := 1789
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 4
  source := 24686
  destination := 1884
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 24702
  destination := 1885
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 24942
  destination := 1916
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 24958
  destination := 1917
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 4
  source := 26734
  destination := 2012
  witness := ⟨#[3, 5, 0, 1, 2, 4], #[2, 3, 4, 0, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 26750
  destination := 2013
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 4
  source := 26990
  destination := 2014
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 27006
  destination := 2015
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 4
  source := 126
  destination := 126
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 382
  destination := 254
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 2174
  destination := 701
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 2430
  destination := 766
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 16510
  destination := 926
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 16766
  destination := 958
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 18558
  destination := 1885
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 18814
  destination := 1917
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 2158
  destination := 693
  witness := ⟨#[1, 3, 0, 2, 4, 5], #[2, 0, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 2414
  destination := 762
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 18542
  destination := 1884
  witness := ⟨#[3, 4, 0, 2, 1, 5], #[2, 4, 3, 0, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 18798
  destination := 1916
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 366
  destination := 246
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 16750
  destination := 956
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 4
  source := 16494
  destination := 922
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 4
  source := 693
  destination := 693
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 2421
  destination := 2421
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 3445
  destination := 2925
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 18805
  destination := 2938
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 19829
  destination := 6893
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 133493
  destination := 6827
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 134517
  destination := 6893
  witness := ⟨#[1, 0, 4, 2, 6, 5, 3], #[1, 0, 3, 6, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 149877
  destination := 39533
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 150901
  destination := 39659
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 526709
  destination := 6844
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 527733
  destination := 39542
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 543093
  destination := 7100
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 544117
  destination := 39670
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 657781
  destination := 43815
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 658805
  destination := 43879
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 674165
  destination := 43893
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 675189
  destination := 44011
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1050997
  destination := 39538
  witness := ⟨#[2, 0, 5, 1, 6, 3, 4], #[1, 3, 0, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1052021
  destination := 39542
  witness := ⟨#[2, 0, 5, 1, 6, 4, 3], #[1, 3, 0, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1067381
  destination := 42222
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1068405
  destination := 43879
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1182069
  destination := 39666
  witness := ⟨#[2, 0, 5, 1, 6, 4, 3], #[1, 3, 0, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1183093
  destination := 39670
  witness := ⟨#[2, 0, 5, 1, 6, 4, 3], #[1, 3, 0, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1198453
  destination := 44010
  witness := ⟨#[2, 0, 4, 3, 6, 5, 1], #[1, 6, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1199477
  destination := 44011
  witness := ⟨#[2, 0, 4, 3, 6, 5, 1], #[1, 6, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1575285
  destination := 44341
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1576309
  destination := 44403
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1591669
  destination := 44405
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1592693
  destination := 44407
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1706357
  destination := 44406
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1707381
  destination := 44407
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1722741
  destination := 44413
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 1723765
  destination := 44415
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 18773
  destination := 2922
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 19797
  destination := 6827
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 149845
  destination := 39525
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 150869
  destination := 39533
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 543061
  destination := 7092
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 544085
  destination := 39666
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 674133
  destination := 43892
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 675157
  destination := 44010
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1067349
  destination := 42218
  witness := ⟨#[1, 2, 0, 6, 5, 3, 4], #[2, 0, 1, 5, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1068373
  destination := 43815
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1198421
  destination := 43892
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1199445
  destination := 43893
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1591637
  destination := 44404
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1592661
  destination := 44406
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1722709
  destination := 44412
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1723733
  destination := 44413
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 526677
  destination := 6828
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 527701
  destination := 39538
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 657749
  destination := 42218
  witness := ⟨#[2, 1, 6, 0, 3, 5, 4], #[3, 1, 0, 4, 6, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 658773
  destination := 42222
  witness := ⟨#[2, 0, 6, 1, 4, 5, 3], #[1, 3, 0, 6, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1575253
  destination := 44340
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 1576277
  destination := 44341
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1706325
  destination := 44404
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1707349
  destination := 44405
  witness := ⟨#[3, 0, 5, 2, 6, 4, 1], #[1, 6, 3, 0, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 1
  source := 7
  destination := 7
  witness := ⟨#[1, 0, 2], #[1, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 2
  source := 47
  destination := 31
  witness := ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 1
  source := 7
  destination := 7
  witness := ⟨#[0, 1, 2], #[0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 2
  source := 43
  destination := 15
  witness := ⟨#[1, 2, 0, 3], #[2, 0, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 2
  source := 59
  destination := 31
  witness := ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 3
  source := 87
  destination := 59
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 3
  source := 95
  destination := 63
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 3
  source := 343
  destination := 187
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 3
  source := 351
  destination := 191
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 3
  source := 599
  destination := 221
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 3
  source := 607
  destination := 223
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 3
  source := 855
  destination := 254
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 3
  source := 863
  destination := 255
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 3
  source := 535
  destination := 185
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 3
  source := 543
  destination := 207
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 3
  source := 791
  destination := 221
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 3
  source := 799
  destination := 223
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨62, (1, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (102383) 67108864, #[(⟨5, 62, 4, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 62, 4, 4, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 693, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1788, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1884, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2012, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01414, maskMove0), (EN.Certificate.SharedKeys.v05065, maskMove1), (EN.Certificate.SharedKeys.v05684, maskMove2), (EN.Certificate.SharedKeys.v06386, maskMove3), (EN.Certificate.SharedKeys.v06796, maskMove4), (EN.Certificate.SharedKeys.v07443, maskMove5), (EN.Certificate.SharedKeys.v08469, maskMove6), (EN.Certificate.SharedKeys.v09156, maskMove7), (EN.Certificate.SharedKeys.v09347, maskMove8), (EN.Certificate.SharedKeys.v09795, maskMove9), (EN.Certificate.SharedKeys.v10047, maskMove10), (EN.Certificate.SharedKeys.v10402, maskMove11), (EN.Certificate.SharedKeys.v10722, maskMove12), (EN.Certificate.SharedKeys.v10960, maskMove13), (EN.Certificate.SharedKeys.v11067, maskMove14), (EN.Certificate.SharedKeys.v11245, maskMove15), (EN.Certificate.SharedKeys.v11470, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨62, (1, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (569655) 67108864, #[(⟨5, 62, 4, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 62, 4, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 126, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 254, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 766, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 926, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01426, maskMove0), (EN.Certificate.SharedKeys.v04118, maskMove17), (EN.Certificate.SharedKeys.v04362, maskMove18), (EN.Certificate.SharedKeys.v05647, maskMove19), (EN.Certificate.SharedKeys.v06768, maskMove20), (EN.Certificate.SharedKeys.v05684, maskMove2), (EN.Certificate.SharedKeys.v06796, maskMove4), (EN.Certificate.SharedKeys.v08469, maskMove6), (EN.Certificate.SharedKeys.v09347, maskMove8), (EN.Certificate.SharedKeys.v07276, maskMove21), (EN.Certificate.SharedKeys.v07842, maskMove22), (EN.Certificate.SharedKeys.v10032, maskMove23), (EN.Certificate.SharedKeys.v10707, maskMove24), (EN.Certificate.SharedKeys.v10047, maskMove10), (EN.Certificate.SharedKeys.v10722, maskMove12), (EN.Certificate.SharedKeys.v11067, maskMove14), (EN.Certificate.SharedKeys.v11470, maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨62, (1, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (571805) 33554432, #[(⟨5, 62, 4, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 62, 4, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 693, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 954, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 762, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1884, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1916, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01417, maskMove0), (EN.Certificate.SharedKeys.v05016, maskMove25), (EN.Certificate.SharedKeys.v05647, maskMove19), (EN.Certificate.SharedKeys.v06335, maskMove26), (EN.Certificate.SharedKeys.v06768, maskMove20), (EN.Certificate.SharedKeys.v07443, maskMove5), (EN.Certificate.SharedKeys.v08469, maskMove6), (EN.Certificate.SharedKeys.v09156, maskMove7), (EN.Certificate.SharedKeys.v09347, maskMove8), (EN.Certificate.SharedKeys.v09762, maskMove27), (EN.Certificate.SharedKeys.v10032, maskMove23), (EN.Certificate.SharedKeys.v10374, maskMove28), (EN.Certificate.SharedKeys.v10707, maskMove24), (EN.Certificate.SharedKeys.v10960, maskMove13), (EN.Certificate.SharedKeys.v11067, maskMove14), (EN.Certificate.SharedKeys.v11245, maskMove15), (EN.Certificate.SharedKeys.v11470, maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨62, (1, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-1884035) 33554432, #[(⟨5, 62, 4, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 62, 4, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 246, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 254, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1788, 6, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 956, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01421, maskMove0), (EN.Certificate.SharedKeys.v04212, maskMove29), (EN.Certificate.SharedKeys.v04362, maskMove18), (EN.Certificate.SharedKeys.v06335, maskMove26), (EN.Certificate.SharedKeys.v06768, maskMove20), (EN.Certificate.SharedKeys.v06386, maskMove3), (EN.Certificate.SharedKeys.v06796, maskMove4), (EN.Certificate.SharedKeys.v09156, maskMove7), (EN.Certificate.SharedKeys.v09347, maskMove8), (EN.Certificate.SharedKeys.v07595, maskMove30), (EN.Certificate.SharedKeys.v07842, maskMove22), (EN.Certificate.SharedKeys.v10374, maskMove28), (EN.Certificate.SharedKeys.v10707, maskMove24), (EN.Certificate.SharedKeys.v10402, maskMove11), (EN.Certificate.SharedKeys.v10722, maskMove12), (EN.Certificate.SharedKeys.v11245, maskMove15), (EN.Certificate.SharedKeys.v11470, maskMove16)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨62, (1, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-4713387) 67108864, #[(⟨5, 62, 4, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 62, 4, 4, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 922, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1884, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 926, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1884, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2012, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 956, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 6, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01413, maskMove0), (EN.Certificate.SharedKeys.v07072, maskMove31), (EN.Certificate.SharedKeys.v07276, maskMove21), (EN.Certificate.SharedKeys.v07595, maskMove30), (EN.Certificate.SharedKeys.v07842, maskMove22), (EN.Certificate.SharedKeys.v09762, maskMove27), (EN.Certificate.SharedKeys.v10032, maskMove23), (EN.Certificate.SharedKeys.v10374, maskMove28), (EN.Certificate.SharedKeys.v10707, maskMove24), (EN.Certificate.SharedKeys.v09795, maskMove9), (EN.Certificate.SharedKeys.v10047, maskMove10), (EN.Certificate.SharedKeys.v10402, maskMove11), (EN.Certificate.SharedKeys.v10722, maskMove12), (EN.Certificate.SharedKeys.v10960, maskMove13), (EN.Certificate.SharedKeys.v11067, maskMove14), (EN.Certificate.SharedKeys.v11245, maskMove15), (EN.Certificate.SharedKeys.v11470, maskMove16)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨693, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-1206063) 16777216, #[(⟨6, 693, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6827, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7100, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43815, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43893, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39538, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44406, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05065, maskMove32), (EN.Certificate.SharedKeys.v16281, maskMove33), (EN.Certificate.SharedKeys.v16932, maskMove34), (EN.Certificate.SharedKeys.v17076, maskMove35), (EN.Certificate.SharedKeys.v18511, maskMove36), (EN.Certificate.SharedKeys.v18052, maskMove37), (EN.Certificate.SharedKeys.v18511, maskMove38), (EN.Certificate.SharedKeys.v21954, maskMove39), (EN.Certificate.SharedKeys.v22577, maskMove40), (EN.Certificate.SharedKeys.v18296, maskMove41), (EN.Certificate.SharedKeys.v22261, maskMove42), (EN.Certificate.SharedKeys.v19221, maskMove43), (EN.Certificate.SharedKeys.v22836, maskMove44), (EN.Certificate.SharedKeys.v25666, maskMove45), (EN.Certificate.SharedKeys.v25837, maskMove46), (EN.Certificate.SharedKeys.v26158, maskMove47), (EN.Certificate.SharedKeys.v26717, maskMove48), (EN.Certificate.SharedKeys.v22101, maskMove49), (EN.Certificate.SharedKeys.v22261, maskMove50), (EN.Certificate.SharedKeys.v24795, maskMove51), (EN.Certificate.SharedKeys.v25837, maskMove52), (EN.Certificate.SharedKeys.v22744, maskMove53), (EN.Certificate.SharedKeys.v22836, maskMove54), (EN.Certificate.SharedKeys.v26651, maskMove55), (EN.Certificate.SharedKeys.v26717, maskMove56), (EN.Certificate.SharedKeys.v27507, maskMove57), (EN.Certificate.SharedKeys.v27756, maskMove58), (EN.Certificate.SharedKeys.v27811, maskMove59), (EN.Certificate.SharedKeys.v27933, maskMove60), (EN.Certificate.SharedKeys.v27867, maskMove61), (EN.Certificate.SharedKeys.v27933, maskMove62), (EN.Certificate.SharedKeys.v28030, maskMove63), (EN.Certificate.SharedKeys.v28073, maskMove64)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨693, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1206063) 16777216, #[(⟨6, 693, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2421, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2925, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2938, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39666, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42222, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44010, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6844, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44405, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44415, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05065, maskMove32), (EN.Certificate.SharedKeys.v16281, maskMove33), (EN.Certificate.SharedKeys.v16932, maskMove34), (EN.Certificate.SharedKeys.v17076, maskMove35), (EN.Certificate.SharedKeys.v18511, maskMove36), (EN.Certificate.SharedKeys.v18052, maskMove37), (EN.Certificate.SharedKeys.v18511, maskMove38), (EN.Certificate.SharedKeys.v21954, maskMove39), (EN.Certificate.SharedKeys.v22577, maskMove40), (EN.Certificate.SharedKeys.v18296, maskMove41), (EN.Certificate.SharedKeys.v22261, maskMove42), (EN.Certificate.SharedKeys.v19221, maskMove43), (EN.Certificate.SharedKeys.v22836, maskMove44), (EN.Certificate.SharedKeys.v25666, maskMove45), (EN.Certificate.SharedKeys.v25837, maskMove46), (EN.Certificate.SharedKeys.v26158, maskMove47), (EN.Certificate.SharedKeys.v26717, maskMove48), (EN.Certificate.SharedKeys.v22101, maskMove49), (EN.Certificate.SharedKeys.v22261, maskMove50), (EN.Certificate.SharedKeys.v24795, maskMove51), (EN.Certificate.SharedKeys.v25837, maskMove52), (EN.Certificate.SharedKeys.v22744, maskMove53), (EN.Certificate.SharedKeys.v22836, maskMove54), (EN.Certificate.SharedKeys.v26651, maskMove55), (EN.Certificate.SharedKeys.v26717, maskMove56), (EN.Certificate.SharedKeys.v27507, maskMove57), (EN.Certificate.SharedKeys.v27756, maskMove58), (EN.Certificate.SharedKeys.v27811, maskMove59), (EN.Certificate.SharedKeys.v27933, maskMove60), (EN.Certificate.SharedKeys.v27867, maskMove61), (EN.Certificate.SharedKeys.v27933, maskMove62), (EN.Certificate.SharedKeys.v28030, maskMove63), (EN.Certificate.SharedKeys.v28073, maskMove64)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨693, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-63671) 16777216, #[(⟨6, 693, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2922, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39659, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43893, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44010, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44011, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42218, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44415, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05064, maskMove32), (EN.Certificate.SharedKeys.v16866, maskMove65), (EN.Certificate.SharedKeys.v17076, maskMove35), (EN.Certificate.SharedKeys.v18052, maskMove66), (EN.Certificate.SharedKeys.v18511, maskMove36), (EN.Certificate.SharedKeys.v21818, maskMove67), (EN.Certificate.SharedKeys.v21954, maskMove39), (EN.Certificate.SharedKeys.v21954, maskMove68), (EN.Certificate.SharedKeys.v22577, maskMove40), (EN.Certificate.SharedKeys.v19047, maskMove69), (EN.Certificate.SharedKeys.v19221, maskMove43), (EN.Certificate.SharedKeys.v22744, maskMove70), (EN.Certificate.SharedKeys.v22836, maskMove44), (EN.Certificate.SharedKeys.v26103, maskMove71), (EN.Certificate.SharedKeys.v26158, maskMove47), (EN.Certificate.SharedKeys.v26651, maskMove72), (EN.Certificate.SharedKeys.v26717, maskMove48), (EN.Certificate.SharedKeys.v24641, maskMove73), (EN.Certificate.SharedKeys.v24795, maskMove51), (EN.Certificate.SharedKeys.v25666, maskMove74), (EN.Certificate.SharedKeys.v25837, maskMove52), (EN.Certificate.SharedKeys.v26103, maskMove75), (EN.Certificate.SharedKeys.v26651, maskMove55), (EN.Certificate.SharedKeys.v26158, maskMove76), (EN.Certificate.SharedKeys.v26717, maskMove56), (EN.Certificate.SharedKeys.v27780, maskMove77), (EN.Certificate.SharedKeys.v27811, maskMove59), (EN.Certificate.SharedKeys.v27867, maskMove78), (EN.Certificate.SharedKeys.v27933, maskMove60), (EN.Certificate.SharedKeys.v27964, maskMove79), (EN.Certificate.SharedKeys.v28030, maskMove63), (EN.Certificate.SharedKeys.v28030, maskMove80), (EN.Certificate.SharedKeys.v28073, maskMove64)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex2 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨693, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-63671) 16777216, #[(⟨6, 693, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2922, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2938, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39525, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39659, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43893, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44010, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44011, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7092, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44412, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44415, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05064, maskMove32), (EN.Certificate.SharedKeys.v16866, maskMove65), (EN.Certificate.SharedKeys.v17076, maskMove35), (EN.Certificate.SharedKeys.v18052, maskMove66), (EN.Certificate.SharedKeys.v18511, maskMove36), (EN.Certificate.SharedKeys.v21818, maskMove67), (EN.Certificate.SharedKeys.v21954, maskMove39), (EN.Certificate.SharedKeys.v21954, maskMove68), (EN.Certificate.SharedKeys.v22577, maskMove40), (EN.Certificate.SharedKeys.v19047, maskMove69), (EN.Certificate.SharedKeys.v19221, maskMove43), (EN.Certificate.SharedKeys.v22744, maskMove70), (EN.Certificate.SharedKeys.v22836, maskMove44), (EN.Certificate.SharedKeys.v26103, maskMove71), (EN.Certificate.SharedKeys.v26158, maskMove47), (EN.Certificate.SharedKeys.v26651, maskMove72), (EN.Certificate.SharedKeys.v26717, maskMove48), (EN.Certificate.SharedKeys.v24641, maskMove73), (EN.Certificate.SharedKeys.v24795, maskMove51), (EN.Certificate.SharedKeys.v25666, maskMove74), (EN.Certificate.SharedKeys.v25837, maskMove52), (EN.Certificate.SharedKeys.v26103, maskMove75), (EN.Certificate.SharedKeys.v26651, maskMove55), (EN.Certificate.SharedKeys.v26158, maskMove76), (EN.Certificate.SharedKeys.v26717, maskMove56), (EN.Certificate.SharedKeys.v27780, maskMove77), (EN.Certificate.SharedKeys.v27811, maskMove59), (EN.Certificate.SharedKeys.v27867, maskMove78), (EN.Certificate.SharedKeys.v27933, maskMove60), (EN.Certificate.SharedKeys.v27964, maskMove79), (EN.Certificate.SharedKeys.v28030, maskMove63), (EN.Certificate.SharedKeys.v28030, maskMove80), (EN.Certificate.SharedKeys.v28073, maskMove64)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex2 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨693, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-123247) 67108864, #[(⟨6, 693, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6828, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44403, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44405, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44406, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44407, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44412, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44415, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05063, maskMove32), (EN.Certificate.SharedKeys.v18082, maskMove81), (EN.Certificate.SharedKeys.v18296, maskMove41), (EN.Certificate.SharedKeys.v22101, maskMove82), (EN.Certificate.SharedKeys.v22261, maskMove42), (EN.Certificate.SharedKeys.v19047, maskMove69), (EN.Certificate.SharedKeys.v19221, maskMove43), (EN.Certificate.SharedKeys.v22744, maskMove70), (EN.Certificate.SharedKeys.v22836, maskMove44), (EN.Certificate.SharedKeys.v24641, maskMove83), (EN.Certificate.SharedKeys.v25666, maskMove45), (EN.Certificate.SharedKeys.v24795, maskMove84), (EN.Certificate.SharedKeys.v25837, maskMove46), (EN.Certificate.SharedKeys.v26103, maskMove71), (EN.Certificate.SharedKeys.v26158, maskMove47), (EN.Certificate.SharedKeys.v26651, maskMove72), (EN.Certificate.SharedKeys.v26717, maskMove48), (EN.Certificate.SharedKeys.v27464, maskMove85), (EN.Certificate.SharedKeys.v27507, maskMove57), (EN.Certificate.SharedKeys.v27507, maskMove86), (EN.Certificate.SharedKeys.v27756, maskMove58), (EN.Certificate.SharedKeys.v27780, maskMove77), (EN.Certificate.SharedKeys.v27811, maskMove59), (EN.Certificate.SharedKeys.v27867, maskMove78), (EN.Certificate.SharedKeys.v27933, maskMove60), (EN.Certificate.SharedKeys.v27780, maskMove87), (EN.Certificate.SharedKeys.v27867, maskMove61), (EN.Certificate.SharedKeys.v27811, maskMove88), (EN.Certificate.SharedKeys.v27933, maskMove62), (EN.Certificate.SharedKeys.v27964, maskMove79), (EN.Certificate.SharedKeys.v28030, maskMove63), (EN.Certificate.SharedKeys.v28030, maskMove80), (EN.Certificate.SharedKeys.v28073, maskMove64)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex4 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨693, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-123247) 67108864, #[(⟨6, 693, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 693, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6828, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6844, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42218, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43815, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7092, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43892, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44010, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44340, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44341, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44403, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44405, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44406, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44407, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44412, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44413, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44415, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05063, maskMove32), (EN.Certificate.SharedKeys.v18082, maskMove81), (EN.Certificate.SharedKeys.v18296, maskMove41), (EN.Certificate.SharedKeys.v22101, maskMove82), (EN.Certificate.SharedKeys.v22261, maskMove42), (EN.Certificate.SharedKeys.v19047, maskMove69), (EN.Certificate.SharedKeys.v19221, maskMove43), (EN.Certificate.SharedKeys.v22744, maskMove70), (EN.Certificate.SharedKeys.v22836, maskMove44), (EN.Certificate.SharedKeys.v24641, maskMove83), (EN.Certificate.SharedKeys.v25666, maskMove45), (EN.Certificate.SharedKeys.v24795, maskMove84), (EN.Certificate.SharedKeys.v25837, maskMove46), (EN.Certificate.SharedKeys.v26103, maskMove71), (EN.Certificate.SharedKeys.v26158, maskMove47), (EN.Certificate.SharedKeys.v26651, maskMove72), (EN.Certificate.SharedKeys.v26717, maskMove48), (EN.Certificate.SharedKeys.v27464, maskMove85), (EN.Certificate.SharedKeys.v27507, maskMove57), (EN.Certificate.SharedKeys.v27507, maskMove86), (EN.Certificate.SharedKeys.v27756, maskMove58), (EN.Certificate.SharedKeys.v27780, maskMove77), (EN.Certificate.SharedKeys.v27811, maskMove59), (EN.Certificate.SharedKeys.v27867, maskMove78), (EN.Certificate.SharedKeys.v27933, maskMove60), (EN.Certificate.SharedKeys.v27780, maskMove87), (EN.Certificate.SharedKeys.v27867, maskMove61), (EN.Certificate.SharedKeys.v27811, maskMove88), (EN.Certificate.SharedKeys.v27933, maskMove62), (EN.Certificate.SharedKeys.v27964, maskMove79), (EN.Certificate.SharedKeys.v28030, maskMove63), (EN.Certificate.SharedKeys.v28030, maskMove80), (EN.Certificate.SharedKeys.v28073, maskMove64)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00693.vertex4 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 1), #[1, 1, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-3100753) 67108864, #[(⟨3, 7, 0, 0, #[1, 1, 0]⟩, 1), (⟨3, 7, 0, 0, #[1, 2, 0]⟩, -1), (⟨4, 15, 0, 0, #[1, 1, 0, 0]⟩, -1), (⟨4, 31, 0, 0, #[1, 1, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 1, 0]⟩, -1), (⟨4, 63, 0, 0, #[1, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00087, maskMove89), (EN.Certificate.SharedKeys.v00295, maskMove90), (EN.Certificate.SharedKeys.v00537, maskMove91), (EN.Certificate.SharedKeys.v00598, maskMove92), (EN.Certificate.SharedKeys.v00690, maskMove93)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-3100753) 67108864, #[(⟨3, 7, 0, 0, #[1, 1, 0]⟩, 1), (⟨3, 7, 0, 0, #[1, 2, 0]⟩, -1), (⟨4, 15, 0, 0, #[1, 1, 0, 0]⟩, -1), (⟨4, 31, 0, 0, #[1, 1, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 1, 0]⟩, -1), (⟨4, 63, 0, 0, #[1, 1, 0, 0]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 1), #[1, 1, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-2672775) 33554432, #[(⟨3, 7, 0, 0, #[1, 1, 0]⟩, 1), (⟨3, 7, 0, 0, #[1, 1, 1]⟩, -1), (⟨4, 15, 3, 3, #[0, 1, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 1, 0]⟩, -2), (⟨4, 63, 0, 0, #[1, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00085, maskMove94), (EN.Certificate.SharedKeys.v00456, maskMove95), (EN.Certificate.SharedKeys.v00598, maskMove92), (EN.Certificate.SharedKeys.v00598, maskMove96), (EN.Certificate.SharedKeys.v00690, maskMove93)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 1), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-102553) 16777216, #[(⟨4, 15, 0, 0, #[0, 1, 0, 1]⟩, 1), (⟨4, 15, 0, 0, #[0, 2, 0, 1]⟩, -1), (⟨5, 59, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 221, 0, 0, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 63, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 0, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 187, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 191, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00286, maskMove90), (EN.Certificate.SharedKeys.v01115, maskMove97), (EN.Certificate.SharedKeys.v01454, maskMove98), (EN.Certificate.SharedKeys.v02039, maskMove99), (EN.Certificate.SharedKeys.v02284, maskMove100), (EN.Certificate.SharedKeys.v02561, maskMove101), (EN.Certificate.SharedKeys.v02797, maskMove102), (EN.Certificate.SharedKeys.v03096, maskMove103), (EN.Certificate.SharedKeys.v03342, maskMove104)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 1), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (220083) 67108864, #[(⟨4, 15, 0, 0, #[0, 1, 0, 1]⟩, 1), (⟨4, 15, 0, 0, #[0, 1, 0, 2]⟩, -1), (⟨5, 185, 4, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 221, 0, 0, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 207, 0, 0, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00281, maskMove90), (EN.Certificate.SharedKeys.v01972, maskMove105), (EN.Certificate.SharedKeys.v02429, maskMove106), (EN.Certificate.SharedKeys.v02561, maskMove101), (EN.Certificate.SharedKeys.v02797, maskMove102), (EN.Certificate.SharedKeys.v02721, maskMove107), (EN.Certificate.SharedKeys.v02928, maskMove108), (EN.Certificate.SharedKeys.v03096, maskMove103), (EN.Certificate.SharedKeys.v03342, maskMove104)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04848
end
