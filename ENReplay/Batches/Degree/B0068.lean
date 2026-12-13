module
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P006
public import ENReplay.Keys.P010
public import ENReplay.Keys.P012
public import ENReplay.Keys.P014
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P026
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P032
public import ENReplay.Keys.P037
public import ENReplay.Keys.P038
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import ENReplay.Keys.P043
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCompact.Counts3Part000
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015
public import ENReplay.Keys.P001
public import ENReplay.Keys.P002
public import ENReplay.Keys.P003
public import ENReplay.Keys.P004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059
public import ENReplay.Keys.P009
public import ENReplay.Keys.P011
public import ENReplay.Keys.P013
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P020

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows04352

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 3
  source := 207
  destination := 207
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 4
  source := 2703
  destination := 761
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 2719
  destination := 927
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 4
  source := 2959
  destination := 1883
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 4
  source := 2975
  destination := 1887
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 4
  source := 10895
  destination := 5911
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 10911
  destination := 5919
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 4
  source := 11151
  destination := 5949
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 4
  source := 11167
  destination := 5951
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 4
  source := 19087
  destination := 1883
  witness := ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 19103
  destination := 1887
  witness := ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 19343
  destination := 5949
  witness := ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 19359
  destination := 5951
  witness := ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 4
  source := 27279
  destination := 5949
  witness := ⟨#[0, 5, 3, 4, 1, 2], #[0, 4, 5, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 27295
  destination := 5951
  witness := ⟨#[0, 5, 3, 4, 1, 2], #[0, 4, 5, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 4
  source := 27535
  destination := 6654
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 27551
  destination := 6655
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 3
  source := 207
  destination := 207
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 17039
  destination := 761
  witness := ⟨#[1, 4, 2, 3, 0, 5], #[4, 0, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 17055
  destination := 927
  witness := ⟨#[0, 4, 2, 3, 1, 5], #[0, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 17295
  destination := 5911
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 17311
  destination := 5919
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 25231
  destination := 1883
  witness := ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 25247
  destination := 1887
  witness := ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 25487
  destination := 5949
  witness := ⟨#[0, 3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 25503
  destination := 5951
  witness := ⟨#[0, 3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 671
  destination := 671
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 2367
  destination := 2367
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 3391
  destination := 2879
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 18751
  destination := 2879
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 19775
  destination := 6847
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 133439
  destination := 2879
  witness := ⟨#[0, 2, 4, 1, 3, 6, 5], #[0, 3, 1, 4, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 134463
  destination := 6847
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 149823
  destination := 39487
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 150847
  destination := 39551
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 526655
  destination := 2879
  witness := ⟨#[0, 4, 2, 3, 1, 6, 5], #[0, 4, 2, 3, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 527679
  destination := 39487
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 543039
  destination := 6847
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 544063
  destination := 39551
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 657727
  destination := 6847
  witness := ⟨#[0, 4, 5, 1, 2, 6, 3], #[0, 3, 4, 6, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 658751
  destination := 39551
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 674111
  destination := 39551
  witness := ⟨#[0, 5, 3, 4, 1, 6, 2], #[0, 4, 6, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 675135
  destination := 41983
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1050943
  destination := 42047
  witness := ⟨#[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1051967
  destination := 42111
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1067327
  destination := 42111
  witness := ⟨#[0, 3, 1, 6, 4, 5, 2], #[0, 2, 6, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1068351
  destination := 42239
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1182015
  destination := 42111
  witness := ⟨#[0, 3, 6, 1, 4, 5, 2], #[0, 3, 6, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1183039
  destination := 42239
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1198399
  destination := 42431
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1199423
  destination := 42495
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1575231
  destination := 42111
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1576255
  destination := 42431
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1591615
  destination := 42239
  witness := ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1592639
  destination := 42495
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1706303
  destination := 42239
  witness := ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1707327
  destination := 42495
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1722687
  destination := 42495
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1723711
  destination := 43007
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 3359
  destination := 2863
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 19743
  destination := 6843
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 134431
  destination := 6843
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 150815
  destination := 39549
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 527647
  destination := 39479
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 544031
  destination := 39549
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 658719
  destination := 39549
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 675103
  destination := 41982
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 1051935
  destination := 42109
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 1068319
  destination := 42238
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 1183007
  destination := 42238
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1199391
  destination := 42494
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1576223
  destination := 42430
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1592607
  destination := 42494
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1707295
  destination := 42494
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1723679
  destination := 43006
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 671
  destination := 671
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 18719
  destination := 2863
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 149791
  destination := 39479
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 543007
  destination := 6843
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 674079
  destination := 39549
  witness := ⟨#[0, 5, 3, 4, 1, 6, 2], #[0, 4, 6, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1067295
  destination := 42109
  witness := ⟨#[0, 3, 1, 6, 4, 5, 2], #[0, 2, 6, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 1198367
  destination := 42430
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 1591583
  destination := 42238
  witness := ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 1722655
  destination := 42494
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 526623
  destination := 2863
  witness := ⟨#[0, 4, 2, 3, 1, 6, 5], #[0, 4, 2, 3, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 657695
  destination := 6843
  witness := ⟨#[0, 4, 5, 1, 2, 6, 3], #[0, 3, 4, 6, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 1575199
  destination := 42109
  witness := ⟨#[0, 6, 3, 4, 1, 5, 2], #[0, 4, 6, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1706271
  destination := 42238
  witness := ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1050911
  destination := 41953
  witness := ⟨#[1, 2, 3, 4, 5, 0, 6], #[5, 0, 1, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 1181983
  destination := 42109
  witness := ⟨#[0, 3, 6, 1, 4, 5, 2], #[0, 3, 6, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 1050943
  destination := 42047
  witness := ⟨#[0, 2, 3, 4, 5, 1, 6], #[0, 5, 1, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 1575231
  destination := 42111
  witness := ⟨#[0, 6, 3, 4, 1, 5, 2], #[0, 4, 6, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 671
  destination := 671
  witness := ⟨#[0, 4, 2, 3, 1, 5], #[0, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 543039
  destination := 6847
  witness := ⟨#[0, 5, 2, 4, 1, 6, 3], #[0, 4, 2, 6, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 657727
  destination := 6847
  witness := ⟨#[0, 5, 4, 2, 1, 6, 3], #[0, 4, 3, 6, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 1591615
  destination := 42239
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 1706303
  destination := 42239
  witness := ⟨#[0, 5, 4, 3, 2, 6, 1], #[0, 6, 4, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-862705) 33554432, #[(⟨5, 207, 0, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 761, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02490, maskMove0), (EN.Certificate.SharedKeys.v06123, maskMove1), (EN.Certificate.SharedKeys.v07349, maskMove2), (EN.Certificate.SharedKeys.v09665, maskMove3), (EN.Certificate.SharedKeys.v10111, maskMove4), (EN.Certificate.SharedKeys.v12364, maskMove5), (EN.Certificate.SharedKeys.v12470, maskMove6), (EN.Certificate.SharedKeys.v12873, maskMove7), (EN.Certificate.SharedKeys.v13188, maskMove8), (EN.Certificate.SharedKeys.v09691, maskMove9), (EN.Certificate.SharedKeys.v10163, maskMove10), (EN.Certificate.SharedKeys.v12907, maskMove11), (EN.Certificate.SharedKeys.v13266, maskMove12), (EN.Certificate.SharedKeys.v12959, maskMove13), (EN.Certificate.SharedKeys.v13318, maskMove14), (EN.Certificate.SharedKeys.v14531, maskMove15), (EN.Certificate.SharedKeys.v14592, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-862705) 33554432, #[(⟨5, 207, 0, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 761, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-166241) 16777216, #[(⟨5, 207, 0, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 7, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 761, 7, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02489, maskMove17), (EN.Certificate.SharedKeys.v06199, maskMove18), (EN.Certificate.SharedKeys.v07384, maskMove19), (EN.Certificate.SharedKeys.v12388, maskMove20), (EN.Certificate.SharedKeys.v12485, maskMove21), (EN.Certificate.SharedKeys.v09691, maskMove9), (EN.Certificate.SharedKeys.v10163, maskMove10), (EN.Certificate.SharedKeys.v12907, maskMove11), (EN.Certificate.SharedKeys.v13266, maskMove12), (EN.Certificate.SharedKeys.v09691, maskMove22), (EN.Certificate.SharedKeys.v10163, maskMove23), (EN.Certificate.SharedKeys.v12907, maskMove24), (EN.Certificate.SharedKeys.v13266, maskMove25), (EN.Certificate.SharedKeys.v12959, maskMove13), (EN.Certificate.SharedKeys.v13318, maskMove14), (EN.Certificate.SharedKeys.v14531, maskMove15), (EN.Certificate.SharedKeys.v14592, maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex4 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨671, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-741593) 67108864, #[(⟨6, 671, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39487, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42047, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42431, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42495, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42495, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04885, maskMove26), (EN.Certificate.SharedKeys.v16208, maskMove27), (EN.Certificate.SharedKeys.v16839, maskMove28), (EN.Certificate.SharedKeys.v16844, maskMove29), (EN.Certificate.SharedKeys.v18352, maskMove30), (EN.Certificate.SharedKeys.v16844, maskMove31), (EN.Certificate.SharedKeys.v18352, maskMove32), (EN.Certificate.SharedKeys.v21738, maskMove33), (EN.Certificate.SharedKeys.v22443, maskMove34), (EN.Certificate.SharedKeys.v16851, maskMove35), (EN.Certificate.SharedKeys.v21742, maskMove36), (EN.Certificate.SharedKeys.v18362, maskMove37), (EN.Certificate.SharedKeys.v22457, maskMove38), (EN.Certificate.SharedKeys.v18362, maskMove39), (EN.Certificate.SharedKeys.v22457, maskMove40), (EN.Certificate.SharedKeys.v22466, maskMove41), (EN.Certificate.SharedKeys.v24444, maskMove42), (EN.Certificate.SharedKeys.v24459, maskMove43), (EN.Certificate.SharedKeys.v24607, maskMove44), (EN.Certificate.SharedKeys.v24612, maskMove45), (EN.Certificate.SharedKeys.v25033, maskMove46), (EN.Certificate.SharedKeys.v24612, maskMove47), (EN.Certificate.SharedKeys.v25033, maskMove48), (EN.Certificate.SharedKeys.v25285, maskMove49), (EN.Certificate.SharedKeys.v25546, maskMove50), (EN.Certificate.SharedKeys.v24619, maskMove51), (EN.Certificate.SharedKeys.v25292, maskMove52), (EN.Certificate.SharedKeys.v25040, maskMove53), (EN.Certificate.SharedKeys.v25555, maskMove54), (EN.Certificate.SharedKeys.v25040, maskMove55), (EN.Certificate.SharedKeys.v25555, maskMove56), (EN.Certificate.SharedKeys.v25563, maskMove57), (EN.Certificate.SharedKeys.v25614, maskMove58)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨671, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (107809) 8388608, #[(⟨6, 671, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39549, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 41982, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42495, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43006, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04884, maskMove26), (EN.Certificate.SharedKeys.v16750, maskMove59), (EN.Certificate.SharedKeys.v16839, maskMove28), (EN.Certificate.SharedKeys.v18260, maskMove60), (EN.Certificate.SharedKeys.v18352, maskMove30), (EN.Certificate.SharedKeys.v18260, maskMove61), (EN.Certificate.SharedKeys.v18352, maskMove32), (EN.Certificate.SharedKeys.v22364, maskMove62), (EN.Certificate.SharedKeys.v22443, maskMove34), (EN.Certificate.SharedKeys.v21718, maskMove63), (EN.Certificate.SharedKeys.v21742, maskMove36), (EN.Certificate.SharedKeys.v22370, maskMove64), (EN.Certificate.SharedKeys.v22457, maskMove38), (EN.Certificate.SharedKeys.v22370, maskMove65), (EN.Certificate.SharedKeys.v22457, maskMove40), (EN.Certificate.SharedKeys.v24420, maskMove66), (EN.Certificate.SharedKeys.v24444, maskMove42), (EN.Certificate.SharedKeys.v24569, maskMove67), (EN.Certificate.SharedKeys.v24607, maskMove44), (EN.Certificate.SharedKeys.v24995, maskMove68), (EN.Certificate.SharedKeys.v25033, maskMove46), (EN.Certificate.SharedKeys.v24995, maskMove69), (EN.Certificate.SharedKeys.v25033, maskMove48), (EN.Certificate.SharedKeys.v25488, maskMove70), (EN.Certificate.SharedKeys.v25546, maskMove50), (EN.Certificate.SharedKeys.v25252, maskMove71), (EN.Certificate.SharedKeys.v25292, maskMove52), (EN.Certificate.SharedKeys.v25497, maskMove72), (EN.Certificate.SharedKeys.v25555, maskMove54), (EN.Certificate.SharedKeys.v25497, maskMove73), (EN.Certificate.SharedKeys.v25555, maskMove56), (EN.Certificate.SharedKeys.v25595, maskMove74), (EN.Certificate.SharedKeys.v25614, maskMove58)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨671, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-224707) 67108864, #[(⟨6, 671, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2863, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43006, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04883, maskMove75), (EN.Certificate.SharedKeys.v16755, maskMove76), (EN.Certificate.SharedKeys.v16844, maskMove29), (EN.Certificate.SharedKeys.v18260, maskMove60), (EN.Certificate.SharedKeys.v18352, maskMove30), (EN.Certificate.SharedKeys.v21713, maskMove77), (EN.Certificate.SharedKeys.v21738, maskMove33), (EN.Certificate.SharedKeys.v22364, maskMove62), (EN.Certificate.SharedKeys.v22443, maskMove34), (EN.Certificate.SharedKeys.v18265, maskMove78), (EN.Certificate.SharedKeys.v18362, maskMove37), (EN.Certificate.SharedKeys.v22370, maskMove64), (EN.Certificate.SharedKeys.v22457, maskMove38), (EN.Certificate.SharedKeys.v22379, maskMove79), (EN.Certificate.SharedKeys.v22466, maskMove41), (EN.Certificate.SharedKeys.v24420, maskMove66), (EN.Certificate.SharedKeys.v24444, maskMove42), (EN.Certificate.SharedKeys.v24575, maskMove80), (EN.Certificate.SharedKeys.v24612, maskMove45), (EN.Certificate.SharedKeys.v24995, maskMove68), (EN.Certificate.SharedKeys.v25033, maskMove46), (EN.Certificate.SharedKeys.v25245, maskMove81), (EN.Certificate.SharedKeys.v25285, maskMove49), (EN.Certificate.SharedKeys.v25488, maskMove70), (EN.Certificate.SharedKeys.v25546, maskMove50), (EN.Certificate.SharedKeys.v25002, maskMove82), (EN.Certificate.SharedKeys.v25040, maskMove53), (EN.Certificate.SharedKeys.v25497, maskMove72), (EN.Certificate.SharedKeys.v25555, maskMove54), (EN.Certificate.SharedKeys.v25505, maskMove83), (EN.Certificate.SharedKeys.v25563, maskMove57), (EN.Certificate.SharedKeys.v25595, maskMove74), (EN.Certificate.SharedKeys.v25614, maskMove58)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-224707) 67108864, #[(⟨6, 671, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2863, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43006, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨671, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-1897) 4194304, #[(⟨6, 671, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2863, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39549, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39549, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42495, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43006, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04882, maskMove26), (EN.Certificate.SharedKeys.v16762, maskMove84), (EN.Certificate.SharedKeys.v16851, maskMove35), (EN.Certificate.SharedKeys.v21718, maskMove63), (EN.Certificate.SharedKeys.v21742, maskMove36), (EN.Certificate.SharedKeys.v18265, maskMove78), (EN.Certificate.SharedKeys.v18362, maskMove37), (EN.Certificate.SharedKeys.v22370, maskMove64), (EN.Certificate.SharedKeys.v22457, maskMove38), (EN.Certificate.SharedKeys.v18265, maskMove85), (EN.Certificate.SharedKeys.v18362, maskMove39), (EN.Certificate.SharedKeys.v22370, maskMove65), (EN.Certificate.SharedKeys.v22457, maskMove40), (EN.Certificate.SharedKeys.v22379, maskMove79), (EN.Certificate.SharedKeys.v22466, maskMove41), (EN.Certificate.SharedKeys.v24420, maskMove66), (EN.Certificate.SharedKeys.v24444, maskMove42), (EN.Certificate.SharedKeys.v24588, maskMove86), (EN.Certificate.SharedKeys.v24619, maskMove51), (EN.Certificate.SharedKeys.v25252, maskMove71), (EN.Certificate.SharedKeys.v25292, maskMove52), (EN.Certificate.SharedKeys.v25002, maskMove82), (EN.Certificate.SharedKeys.v25040, maskMove53), (EN.Certificate.SharedKeys.v25497, maskMove72), (EN.Certificate.SharedKeys.v25555, maskMove54), (EN.Certificate.SharedKeys.v25002, maskMove87), (EN.Certificate.SharedKeys.v25040, maskMove55), (EN.Certificate.SharedKeys.v25497, maskMove73), (EN.Certificate.SharedKeys.v25555, maskMove56), (EN.Certificate.SharedKeys.v25505, maskMove83), (EN.Certificate.SharedKeys.v25563, maskMove57), (EN.Certificate.SharedKeys.v25595, maskMove74), (EN.Certificate.SharedKeys.v25614, maskMove58)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex4 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨671, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (269719) 33554432, #[(⟨6, 671, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 41953, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42047, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42111, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42238, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42430, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42495, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43006, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04881, maskMove26), (EN.Certificate.SharedKeys.v24143, maskMove88), (EN.Certificate.SharedKeys.v24459, maskMove43), (EN.Certificate.SharedKeys.v24569, maskMove67), (EN.Certificate.SharedKeys.v24607, maskMove44), (EN.Certificate.SharedKeys.v24575, maskMove80), (EN.Certificate.SharedKeys.v24612, maskMove45), (EN.Certificate.SharedKeys.v24995, maskMove68), (EN.Certificate.SharedKeys.v25033, maskMove46), (EN.Certificate.SharedKeys.v24575, maskMove89), (EN.Certificate.SharedKeys.v24612, maskMove47), (EN.Certificate.SharedKeys.v24995, maskMove69), (EN.Certificate.SharedKeys.v25033, maskMove48), (EN.Certificate.SharedKeys.v25245, maskMove81), (EN.Certificate.SharedKeys.v25285, maskMove49), (EN.Certificate.SharedKeys.v25488, maskMove70), (EN.Certificate.SharedKeys.v25546, maskMove50), (EN.Certificate.SharedKeys.v24588, maskMove86), (EN.Certificate.SharedKeys.v24619, maskMove51), (EN.Certificate.SharedKeys.v25252, maskMove71), (EN.Certificate.SharedKeys.v25292, maskMove52), (EN.Certificate.SharedKeys.v25002, maskMove82), (EN.Certificate.SharedKeys.v25040, maskMove53), (EN.Certificate.SharedKeys.v25497, maskMove72), (EN.Certificate.SharedKeys.v25555, maskMove54), (EN.Certificate.SharedKeys.v25002, maskMove87), (EN.Certificate.SharedKeys.v25040, maskMove55), (EN.Certificate.SharedKeys.v25497, maskMove73), (EN.Certificate.SharedKeys.v25555, maskMove56), (EN.Certificate.SharedKeys.v25505, maskMove83), (EN.Certificate.SharedKeys.v25563, maskMove57), (EN.Certificate.SharedKeys.v25595, maskMove74), (EN.Certificate.SharedKeys.v25614, maskMove58)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex5 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨671, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-272877) 16777216, #[(⟨6, 671, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 6847, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39487, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 41983, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42047, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 42239, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 42431, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42495, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 43007, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04889, maskMove26), (EN.Certificate.SharedKeys.v16209, maskMove27), (EN.Certificate.SharedKeys.v16852, maskMove28), (EN.Certificate.SharedKeys.v16852, maskMove29), (EN.Certificate.SharedKeys.v18365, maskMove30), (EN.Certificate.SharedKeys.v16852, maskMove31), (EN.Certificate.SharedKeys.v18365, maskMove32), (EN.Certificate.SharedKeys.v21745, maskMove33), (EN.Certificate.SharedKeys.v22467, maskMove34), (EN.Certificate.SharedKeys.v16852, maskMove35), (EN.Certificate.SharedKeys.v21745, maskMove36), (EN.Certificate.SharedKeys.v18365, maskMove37), (EN.Certificate.SharedKeys.v22467, maskMove38), (EN.Certificate.SharedKeys.v18365, maskMove39), (EN.Certificate.SharedKeys.v22467, maskMove40), (EN.Certificate.SharedKeys.v22467, maskMove41), (EN.Certificate.SharedKeys.v24445, maskMove42), (EN.Certificate.SharedKeys.v24455, maskMove90), (EN.Certificate.SharedKeys.v24614, maskMove44), (EN.Certificate.SharedKeys.v24614, maskMove45), (EN.Certificate.SharedKeys.v25042, maskMove46), (EN.Certificate.SharedKeys.v24614, maskMove47), (EN.Certificate.SharedKeys.v25042, maskMove48), (EN.Certificate.SharedKeys.v25294, maskMove49), (EN.Certificate.SharedKeys.v25564, maskMove50), (EN.Certificate.SharedKeys.v24614, maskMove91), (EN.Certificate.SharedKeys.v25294, maskMove52), (EN.Certificate.SharedKeys.v25042, maskMove53), (EN.Certificate.SharedKeys.v25564, maskMove54), (EN.Certificate.SharedKeys.v25042, maskMove55), (EN.Certificate.SharedKeys.v25564, maskMove56), (EN.Certificate.SharedKeys.v25564, maskMove57), (EN.Certificate.SharedKeys.v25615, maskMove58)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨671, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (101841) 67108864, #[(⟨6, 671, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2863, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39549, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 39551, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 39479, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 42495, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 42430, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43006, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04888, maskMove92), (EN.Certificate.SharedKeys.v16763, maskMove59), (EN.Certificate.SharedKeys.v16852, maskMove28), (EN.Certificate.SharedKeys.v18268, maskMove60), (EN.Certificate.SharedKeys.v18365, maskMove30), (EN.Certificate.SharedKeys.v18268, maskMove61), (EN.Certificate.SharedKeys.v18365, maskMove32), (EN.Certificate.SharedKeys.v22380, maskMove62), (EN.Certificate.SharedKeys.v22467, maskMove34), (EN.Certificate.SharedKeys.v21722, maskMove63), (EN.Certificate.SharedKeys.v21745, maskMove36), (EN.Certificate.SharedKeys.v22380, maskMove64), (EN.Certificate.SharedKeys.v22467, maskMove38), (EN.Certificate.SharedKeys.v22380, maskMove65), (EN.Certificate.SharedKeys.v22467, maskMove40), (EN.Certificate.SharedKeys.v24421, maskMove66), (EN.Certificate.SharedKeys.v24445, maskMove42), (EN.Certificate.SharedKeys.v24578, maskMove67), (EN.Certificate.SharedKeys.v24614, maskMove44), (EN.Certificate.SharedKeys.v25004, maskMove68), (EN.Certificate.SharedKeys.v25042, maskMove46), (EN.Certificate.SharedKeys.v25004, maskMove69), (EN.Certificate.SharedKeys.v25042, maskMove48), (EN.Certificate.SharedKeys.v25506, maskMove70), (EN.Certificate.SharedKeys.v25564, maskMove50), (EN.Certificate.SharedKeys.v25254, maskMove71), (EN.Certificate.SharedKeys.v25294, maskMove52), (EN.Certificate.SharedKeys.v25506, maskMove72), (EN.Certificate.SharedKeys.v25564, maskMove54), (EN.Certificate.SharedKeys.v25506, maskMove73), (EN.Certificate.SharedKeys.v25564, maskMove56), (EN.Certificate.SharedKeys.v25596, maskMove74), (EN.Certificate.SharedKeys.v25615, maskMove58)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨671, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (101841) 67108864, #[(⟨6, 671, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2863, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39479, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 39551, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 41982, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42430, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 42495, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 43006, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04888, maskMove92), (EN.Certificate.SharedKeys.v16763, maskMove59), (EN.Certificate.SharedKeys.v16852, maskMove28), (EN.Certificate.SharedKeys.v18268, maskMove60), (EN.Certificate.SharedKeys.v18365, maskMove30), (EN.Certificate.SharedKeys.v18268, maskMove61), (EN.Certificate.SharedKeys.v18365, maskMove32), (EN.Certificate.SharedKeys.v22380, maskMove62), (EN.Certificate.SharedKeys.v22467, maskMove34), (EN.Certificate.SharedKeys.v21722, maskMove63), (EN.Certificate.SharedKeys.v21745, maskMove36), (EN.Certificate.SharedKeys.v22380, maskMove64), (EN.Certificate.SharedKeys.v22467, maskMove38), (EN.Certificate.SharedKeys.v22380, maskMove65), (EN.Certificate.SharedKeys.v22467, maskMove40), (EN.Certificate.SharedKeys.v24421, maskMove66), (EN.Certificate.SharedKeys.v24445, maskMove42), (EN.Certificate.SharedKeys.v24578, maskMove67), (EN.Certificate.SharedKeys.v24614, maskMove44), (EN.Certificate.SharedKeys.v25004, maskMove68), (EN.Certificate.SharedKeys.v25042, maskMove46), (EN.Certificate.SharedKeys.v25004, maskMove69), (EN.Certificate.SharedKeys.v25042, maskMove48), (EN.Certificate.SharedKeys.v25506, maskMove70), (EN.Certificate.SharedKeys.v25564, maskMove50), (EN.Certificate.SharedKeys.v25254, maskMove71), (EN.Certificate.SharedKeys.v25294, maskMove52), (EN.Certificate.SharedKeys.v25506, maskMove72), (EN.Certificate.SharedKeys.v25564, maskMove54), (EN.Certificate.SharedKeys.v25506, maskMove73), (EN.Certificate.SharedKeys.v25564, maskMove56), (EN.Certificate.SharedKeys.v25596, maskMove74), (EN.Certificate.SharedKeys.v25615, maskMove58)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex1 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (101841) 67108864, #[(⟨6, 671, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2863, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39479, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 39551, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 41982, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42430, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 42495, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 43006, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨671, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (101841) 67108864, #[(⟨6, 671, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2863, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39549, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 39551, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 41982, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 42495, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 43006, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04888, maskMove92), (EN.Certificate.SharedKeys.v16763, maskMove59), (EN.Certificate.SharedKeys.v16852, maskMove28), (EN.Certificate.SharedKeys.v18268, maskMove60), (EN.Certificate.SharedKeys.v18365, maskMove30), (EN.Certificate.SharedKeys.v18268, maskMove61), (EN.Certificate.SharedKeys.v18365, maskMove32), (EN.Certificate.SharedKeys.v22380, maskMove62), (EN.Certificate.SharedKeys.v22467, maskMove34), (EN.Certificate.SharedKeys.v21722, maskMove63), (EN.Certificate.SharedKeys.v21745, maskMove36), (EN.Certificate.SharedKeys.v22380, maskMove64), (EN.Certificate.SharedKeys.v22467, maskMove38), (EN.Certificate.SharedKeys.v22380, maskMove65), (EN.Certificate.SharedKeys.v22467, maskMove40), (EN.Certificate.SharedKeys.v24421, maskMove66), (EN.Certificate.SharedKeys.v24445, maskMove42), (EN.Certificate.SharedKeys.v24578, maskMove67), (EN.Certificate.SharedKeys.v24614, maskMove44), (EN.Certificate.SharedKeys.v25004, maskMove68), (EN.Certificate.SharedKeys.v25042, maskMove46), (EN.Certificate.SharedKeys.v25004, maskMove69), (EN.Certificate.SharedKeys.v25042, maskMove48), (EN.Certificate.SharedKeys.v25506, maskMove70), (EN.Certificate.SharedKeys.v25564, maskMove50), (EN.Certificate.SharedKeys.v25254, maskMove71), (EN.Certificate.SharedKeys.v25294, maskMove52), (EN.Certificate.SharedKeys.v25506, maskMove72), (EN.Certificate.SharedKeys.v25564, maskMove54), (EN.Certificate.SharedKeys.v25506, maskMove73), (EN.Certificate.SharedKeys.v25564, maskMove56), (EN.Certificate.SharedKeys.v25596, maskMove74), (EN.Certificate.SharedKeys.v25615, maskMove58)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨671, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-3501) 524288, #[(⟨6, 671, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 41953, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42047, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 42111, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 42238, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 42239, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 42430, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42431, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 42495, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 43006, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04887, maskMove26), (EN.Certificate.SharedKeys.v24132, maskMove88), (EN.Certificate.SharedKeys.v24455, maskMove90), (EN.Certificate.SharedKeys.v24578, maskMove67), (EN.Certificate.SharedKeys.v24614, maskMove44), (EN.Certificate.SharedKeys.v24578, maskMove80), (EN.Certificate.SharedKeys.v24614, maskMove45), (EN.Certificate.SharedKeys.v25004, maskMove68), (EN.Certificate.SharedKeys.v25042, maskMove46), (EN.Certificate.SharedKeys.v24578, maskMove89), (EN.Certificate.SharedKeys.v24614, maskMove47), (EN.Certificate.SharedKeys.v25004, maskMove69), (EN.Certificate.SharedKeys.v25042, maskMove48), (EN.Certificate.SharedKeys.v25254, maskMove81), (EN.Certificate.SharedKeys.v25294, maskMove49), (EN.Certificate.SharedKeys.v25506, maskMove70), (EN.Certificate.SharedKeys.v25564, maskMove50), (EN.Certificate.SharedKeys.v24578, maskMove86), (EN.Certificate.SharedKeys.v24614, maskMove91), (EN.Certificate.SharedKeys.v25254, maskMove71), (EN.Certificate.SharedKeys.v25294, maskMove52), (EN.Certificate.SharedKeys.v25004, maskMove82), (EN.Certificate.SharedKeys.v25042, maskMove53), (EN.Certificate.SharedKeys.v25506, maskMove72), (EN.Certificate.SharedKeys.v25564, maskMove54), (EN.Certificate.SharedKeys.v25004, maskMove87), (EN.Certificate.SharedKeys.v25042, maskMove55), (EN.Certificate.SharedKeys.v25506, maskMove73), (EN.Certificate.SharedKeys.v25564, maskMove56), (EN.Certificate.SharedKeys.v25506, maskMove83), (EN.Certificate.SharedKeys.v25564, maskMove57), (EN.Certificate.SharedKeys.v25596, maskMove74), (EN.Certificate.SharedKeys.v25615, maskMove58)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex5 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨671, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-154027) 16777216, #[(⟨6, 671, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2879, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39487, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39487, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 41983, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42047, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42111, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 42431, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42431, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43007, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04894, maskMove26), (EN.Certificate.SharedKeys.v16211, maskMove27), (EN.Certificate.SharedKeys.v16853, maskMove28), (EN.Certificate.SharedKeys.v16854, maskMove29), (EN.Certificate.SharedKeys.v18367, maskMove30), (EN.Certificate.SharedKeys.v16854, maskMove31), (EN.Certificate.SharedKeys.v18367, maskMove32), (EN.Certificate.SharedKeys.v21746, maskMove33), (EN.Certificate.SharedKeys.v22469, maskMove34), (EN.Certificate.SharedKeys.v16853, maskMove35), (EN.Certificate.SharedKeys.v21747, maskMove36), (EN.Certificate.SharedKeys.v18367, maskMove93), (EN.Certificate.SharedKeys.v22471, maskMove38), (EN.Certificate.SharedKeys.v18367, maskMove94), (EN.Certificate.SharedKeys.v22471, maskMove40), (EN.Certificate.SharedKeys.v22469, maskMove41), (EN.Certificate.SharedKeys.v24447, maskMove42), (EN.Certificate.SharedKeys.v24459, maskMove90), (EN.Certificate.SharedKeys.v24617, maskMove44), (EN.Certificate.SharedKeys.v24619, maskMove45), (EN.Certificate.SharedKeys.v25045, maskMove46), (EN.Certificate.SharedKeys.v24619, maskMove47), (EN.Certificate.SharedKeys.v25045, maskMove48), (EN.Certificate.SharedKeys.v25297, maskMove49), (EN.Certificate.SharedKeys.v25568, maskMove50), (EN.Certificate.SharedKeys.v24617, maskMove91), (EN.Certificate.SharedKeys.v25298, maskMove52), (EN.Certificate.SharedKeys.v25045, maskMove95), (EN.Certificate.SharedKeys.v25569, maskMove54), (EN.Certificate.SharedKeys.v25045, maskMove96), (EN.Certificate.SharedKeys.v25569, maskMove56), (EN.Certificate.SharedKeys.v25568, maskMove57), (EN.Certificate.SharedKeys.v25617, maskMove58)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04352
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04368

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 4
  source := 671
  destination := 671
  witness := ⟨#[0, 4, 2, 3, 1, 5], #[0, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 5
  source := 3359
  destination := 2863
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 3391
  destination := 2879
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 19743
  destination := 6843
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 19775
  destination := 6847
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 134431
  destination := 6843
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 134463
  destination := 6847
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 150815
  destination := 39549
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 150847
  destination := 39551
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 527647
  destination := 39479
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 527679
  destination := 39487
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 544031
  destination := 39549
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 544063
  destination := 39551
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 658719
  destination := 39549
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 658751
  destination := 39551
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 675103
  destination := 41982
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 675135
  destination := 41983
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1051935
  destination := 42109
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1051967
  destination := 42111
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1068319
  destination := 42238
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1068351
  destination := 42239
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1183007
  destination := 42238
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1183039
  destination := 42239
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1199391
  destination := 42494
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1199423
  destination := 42495
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1576223
  destination := 42430
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1576255
  destination := 42431
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1592607
  destination := 42494
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1592639
  destination := 42495
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1707295
  destination := 42494
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1707327
  destination := 42495
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1723679
  destination := 43006
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1723711
  destination := 43007
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 4
  source := 671
  destination := 671
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 18719
  destination := 2863
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 18751
  destination := 2879
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 149791
  destination := 39479
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 149823
  destination := 39487
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 543007
  destination := 6843
  witness := ⟨#[0, 5, 2, 4, 1, 6, 3], #[0, 4, 2, 6, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 543039
  destination := 6847
  witness := ⟨#[0, 5, 2, 4, 1, 6, 3], #[0, 4, 2, 6, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 674079
  destination := 39549
  witness := ⟨#[0, 5, 3, 4, 1, 6, 2], #[0, 4, 6, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 674111
  destination := 39551
  witness := ⟨#[0, 5, 3, 4, 1, 6, 2], #[0, 4, 6, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1067295
  destination := 42109
  witness := ⟨#[0, 3, 1, 6, 4, 5, 2], #[0, 2, 6, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1067327
  destination := 42111
  witness := ⟨#[0, 3, 1, 6, 4, 5, 2], #[0, 2, 6, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1198367
  destination := 42430
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1198399
  destination := 42431
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1591583
  destination := 42238
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1591615
  destination := 42239
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1722655
  destination := 42494
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1722687
  destination := 42495
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 4
  source := 671
  destination := 671
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1050911
  destination := 41953
  witness := ⟨#[1, 2, 3, 4, 5, 0, 6], #[5, 0, 1, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1050943
  destination := 42047
  witness := ⟨#[0, 2, 3, 4, 5, 1, 6], #[0, 5, 1, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1181983
  destination := 42109
  witness := ⟨#[0, 3, 6, 1, 4, 5, 2], #[0, 3, 6, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1182015
  destination := 42111
  witness := ⟨#[0, 3, 6, 1, 4, 5, 2], #[0, 3, 6, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1575199
  destination := 42109
  witness := ⟨#[0, 6, 3, 4, 1, 5, 2], #[0, 4, 6, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1575231
  destination := 42111
  witness := ⟨#[0, 6, 3, 4, 1, 5, 2], #[0, 4, 6, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1706271
  destination := 42238
  witness := ⟨#[0, 5, 4, 3, 2, 6, 1], #[0, 6, 4, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1706303
  destination := 42239
  witness := ⟨#[0, 5, 4, 3, 2, 6, 1], #[0, 6, 4, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 3
  source := 207
  destination := 207
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 927
  destination := 927
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 2719
  destination := 927
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 2975
  destination := 1887
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 8863
  destination := 927
  witness := ⟨#[0, 2, 4, 1, 3, 5], #[0, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 9119
  destination := 1887
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 10911
  destination := 5919
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 11167
  destination := 5951
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 17055
  destination := 927
  witness := ⟨#[0, 4, 2, 3, 1, 5], #[0, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 17311
  destination := 5919
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 19103
  destination := 1887
  witness := ⟨#[0, 5, 2, 4, 1, 3], #[0, 4, 2, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 19359
  destination := 5951
  witness := ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 25247
  destination := 1887
  witness := ⟨#[0, 5, 4, 2, 1, 3], #[0, 4, 3, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 25503
  destination := 5951
  witness := ⟨#[0, 3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 27295
  destination := 5951
  witness := ⟨#[0, 5, 3, 4, 1, 2], #[0, 4, 5, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 27551
  destination := 6655
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 3
  source := 207
  destination := 207
  witness := ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 911
  destination := 761
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 2959
  destination := 1883
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 9103
  destination := 1883
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 11151
  destination := 5949
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 17295
  destination := 5911
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 19343
  destination := 5949
  witness := ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 25487
  destination := 5949
  witness := ⟨#[0, 3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 27535
  destination := 6654
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 3
  source := 207
  destination := 207
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 2703
  destination := 761
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 10895
  destination := 5911
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 19087
  destination := 1883
  witness := ⟨#[0, 5, 2, 4, 1, 3], #[0, 4, 2, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 27279
  destination := 5949
  witness := ⟨#[0, 5, 3, 4, 1, 2], #[0, 4, 5, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 2367
  destination := 2367
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 133439
  destination := 2879
  witness := ⟨#[0, 2, 4, 1, 3, 6, 5], #[0, 3, 1, 4, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 526655
  destination := 2879
  witness := ⟨#[0, 4, 2, 3, 1, 6, 5], #[0, 4, 2, 3, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 657727
  destination := 6847
  witness := ⟨#[0, 5, 4, 2, 1, 6, 3], #[0, 4, 3, 6, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 1050943
  destination := 42047
  witness := ⟨#[0, 1, 3, 4, 6, 2, 5], #[0, 1, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨671, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-103177) 33554432, #[(⟨6, 671, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2863, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39549, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 41982, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42495, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43006, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04892, maskMove0), (EN.Certificate.SharedKeys.v16764, maskMove1), (EN.Certificate.SharedKeys.v16853, maskMove2), (EN.Certificate.SharedKeys.v18270, maskMove3), (EN.Certificate.SharedKeys.v18367, maskMove4), (EN.Certificate.SharedKeys.v18270, maskMove5), (EN.Certificate.SharedKeys.v18367, maskMove6), (EN.Certificate.SharedKeys.v22382, maskMove7), (EN.Certificate.SharedKeys.v22469, maskMove8), (EN.Certificate.SharedKeys.v21724, maskMove9), (EN.Certificate.SharedKeys.v21747, maskMove10), (EN.Certificate.SharedKeys.v22384, maskMove11), (EN.Certificate.SharedKeys.v22471, maskMove12), (EN.Certificate.SharedKeys.v22384, maskMove13), (EN.Certificate.SharedKeys.v22471, maskMove14), (EN.Certificate.SharedKeys.v24423, maskMove15), (EN.Certificate.SharedKeys.v24447, maskMove16), (EN.Certificate.SharedKeys.v24581, maskMove17), (EN.Certificate.SharedKeys.v24617, maskMove18), (EN.Certificate.SharedKeys.v25007, maskMove19), (EN.Certificate.SharedKeys.v25045, maskMove20), (EN.Certificate.SharedKeys.v25007, maskMove21), (EN.Certificate.SharedKeys.v25045, maskMove22), (EN.Certificate.SharedKeys.v25510, maskMove23), (EN.Certificate.SharedKeys.v25568, maskMove24), (EN.Certificate.SharedKeys.v25258, maskMove25), (EN.Certificate.SharedKeys.v25298, maskMove26), (EN.Certificate.SharedKeys.v25511, maskMove27), (EN.Certificate.SharedKeys.v25569, maskMove28), (EN.Certificate.SharedKeys.v25511, maskMove29), (EN.Certificate.SharedKeys.v25569, maskMove30), (EN.Certificate.SharedKeys.v25598, maskMove31), (EN.Certificate.SharedKeys.v25617, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨671, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (104183) 67108864, #[(⟨6, 671, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2863, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39479, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39549, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42430, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42495, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43006, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04893, maskMove33), (EN.Certificate.SharedKeys.v16766, maskMove34), (EN.Certificate.SharedKeys.v16854, maskMove35), (EN.Certificate.SharedKeys.v18270, maskMove3), (EN.Certificate.SharedKeys.v18367, maskMove4), (EN.Certificate.SharedKeys.v21723, maskMove36), (EN.Certificate.SharedKeys.v21746, maskMove37), (EN.Certificate.SharedKeys.v22382, maskMove7), (EN.Certificate.SharedKeys.v22469, maskMove8), (EN.Certificate.SharedKeys.v18270, maskMove38), (EN.Certificate.SharedKeys.v18367, maskMove39), (EN.Certificate.SharedKeys.v22384, maskMove11), (EN.Certificate.SharedKeys.v22471, maskMove12), (EN.Certificate.SharedKeys.v22382, maskMove40), (EN.Certificate.SharedKeys.v22469, maskMove41), (EN.Certificate.SharedKeys.v24423, maskMove15), (EN.Certificate.SharedKeys.v24447, maskMove16), (EN.Certificate.SharedKeys.v24583, maskMove42), (EN.Certificate.SharedKeys.v24619, maskMove43), (EN.Certificate.SharedKeys.v25007, maskMove19), (EN.Certificate.SharedKeys.v25045, maskMove20), (EN.Certificate.SharedKeys.v25257, maskMove44), (EN.Certificate.SharedKeys.v25297, maskMove45), (EN.Certificate.SharedKeys.v25510, maskMove23), (EN.Certificate.SharedKeys.v25568, maskMove24), (EN.Certificate.SharedKeys.v25007, maskMove46), (EN.Certificate.SharedKeys.v25045, maskMove47), (EN.Certificate.SharedKeys.v25511, maskMove27), (EN.Certificate.SharedKeys.v25569, maskMove28), (EN.Certificate.SharedKeys.v25510, maskMove48), (EN.Certificate.SharedKeys.v25568, maskMove49), (EN.Certificate.SharedKeys.v25598, maskMove31), (EN.Certificate.SharedKeys.v25617, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (104183) 67108864, #[(⟨6, 671, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2863, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39479, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39549, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42430, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42495, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43006, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨671, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-103177) 33554432, #[(⟨6, 671, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2863, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39549, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39549, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42495, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43006, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04892, maskMove0), (EN.Certificate.SharedKeys.v16764, maskMove1), (EN.Certificate.SharedKeys.v16853, maskMove2), (EN.Certificate.SharedKeys.v18270, maskMove3), (EN.Certificate.SharedKeys.v18367, maskMove4), (EN.Certificate.SharedKeys.v18270, maskMove5), (EN.Certificate.SharedKeys.v18367, maskMove6), (EN.Certificate.SharedKeys.v22382, maskMove7), (EN.Certificate.SharedKeys.v22469, maskMove8), (EN.Certificate.SharedKeys.v21724, maskMove9), (EN.Certificate.SharedKeys.v21747, maskMove10), (EN.Certificate.SharedKeys.v22384, maskMove11), (EN.Certificate.SharedKeys.v22471, maskMove12), (EN.Certificate.SharedKeys.v22384, maskMove13), (EN.Certificate.SharedKeys.v22471, maskMove14), (EN.Certificate.SharedKeys.v24423, maskMove15), (EN.Certificate.SharedKeys.v24447, maskMove16), (EN.Certificate.SharedKeys.v24581, maskMove17), (EN.Certificate.SharedKeys.v24617, maskMove18), (EN.Certificate.SharedKeys.v25007, maskMove19), (EN.Certificate.SharedKeys.v25045, maskMove20), (EN.Certificate.SharedKeys.v25007, maskMove21), (EN.Certificate.SharedKeys.v25045, maskMove22), (EN.Certificate.SharedKeys.v25510, maskMove23), (EN.Certificate.SharedKeys.v25568, maskMove24), (EN.Certificate.SharedKeys.v25258, maskMove25), (EN.Certificate.SharedKeys.v25298, maskMove26), (EN.Certificate.SharedKeys.v25511, maskMove27), (EN.Certificate.SharedKeys.v25569, maskMove28), (EN.Certificate.SharedKeys.v25511, maskMove29), (EN.Certificate.SharedKeys.v25569, maskMove30), (EN.Certificate.SharedKeys.v25598, maskMove31), (EN.Certificate.SharedKeys.v25617, maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨671, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-100491) 8388608, #[(⟨6, 671, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 41953, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42047, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42111, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42109, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42111, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42238, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 42239, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 42430, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42495, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42430, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42495, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43006, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04891, maskMove50), (EN.Certificate.SharedKeys.v24135, maskMove51), (EN.Certificate.SharedKeys.v24459, maskMove52), (EN.Certificate.SharedKeys.v24581, maskMove17), (EN.Certificate.SharedKeys.v24617, maskMove18), (EN.Certificate.SharedKeys.v24583, maskMove42), (EN.Certificate.SharedKeys.v24619, maskMove43), (EN.Certificate.SharedKeys.v25007, maskMove19), (EN.Certificate.SharedKeys.v25045, maskMove20), (EN.Certificate.SharedKeys.v24583, maskMove53), (EN.Certificate.SharedKeys.v24619, maskMove54), (EN.Certificate.SharedKeys.v25007, maskMove21), (EN.Certificate.SharedKeys.v25045, maskMove22), (EN.Certificate.SharedKeys.v25257, maskMove44), (EN.Certificate.SharedKeys.v25297, maskMove45), (EN.Certificate.SharedKeys.v25510, maskMove23), (EN.Certificate.SharedKeys.v25568, maskMove24), (EN.Certificate.SharedKeys.v24581, maskMove55), (EN.Certificate.SharedKeys.v24617, maskMove56), (EN.Certificate.SharedKeys.v25258, maskMove25), (EN.Certificate.SharedKeys.v25298, maskMove26), (EN.Certificate.SharedKeys.v25007, maskMove46), (EN.Certificate.SharedKeys.v25045, maskMove47), (EN.Certificate.SharedKeys.v25511, maskMove27), (EN.Certificate.SharedKeys.v25569, maskMove28), (EN.Certificate.SharedKeys.v25007, maskMove57), (EN.Certificate.SharedKeys.v25045, maskMove58), (EN.Certificate.SharedKeys.v25511, maskMove29), (EN.Certificate.SharedKeys.v25569, maskMove30), (EN.Certificate.SharedKeys.v25510, maskMove48), (EN.Certificate.SharedKeys.v25568, maskMove49), (EN.Certificate.SharedKeys.v25598, maskMove31), (EN.Certificate.SharedKeys.v25617, maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex5 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨207, (1, 4), (1, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-1046439) 67108864, #[(⟨5, 207, 6, 6, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 6, 6, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 927, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 5919, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5919, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 12, 12, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6655, 11, 11, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02504, maskMove59), (EN.Certificate.SharedKeys.v04899, maskMove50), (EN.Certificate.SharedKeys.v07390, maskMove60), (EN.Certificate.SharedKeys.v07406, maskMove61), (EN.Certificate.SharedKeys.v10210, maskMove62), (EN.Certificate.SharedKeys.v07406, maskMove63), (EN.Certificate.SharedKeys.v10210, maskMove64), (EN.Certificate.SharedKeys.v12500, maskMove65), (EN.Certificate.SharedKeys.v13349, maskMove66), (EN.Certificate.SharedKeys.v07390, maskMove67), (EN.Certificate.SharedKeys.v12510, maskMove68), (EN.Certificate.SharedKeys.v10210, maskMove69), (EN.Certificate.SharedKeys.v13388, maskMove70), (EN.Certificate.SharedKeys.v10210, maskMove71), (EN.Certificate.SharedKeys.v13388, maskMove72), (EN.Certificate.SharedKeys.v13349, maskMove73), (EN.Certificate.SharedKeys.v14596, maskMove74)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨207, (1, 4), (1, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-529439) 67108864, #[(⟨5, 207, 6, 6, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 6, 6, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 761, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 12, 12, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 12, 12, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6654, 11, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 11, 11, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02502, maskMove75), (EN.Certificate.SharedKeys.v06110, maskMove76), (EN.Certificate.SharedKeys.v07390, maskMove60), (EN.Certificate.SharedKeys.v09738, maskMove77), (EN.Certificate.SharedKeys.v10210, maskMove62), (EN.Certificate.SharedKeys.v09738, maskMove78), (EN.Certificate.SharedKeys.v10210, maskMove64), (EN.Certificate.SharedKeys.v12990, maskMove79), (EN.Certificate.SharedKeys.v13349, maskMove66), (EN.Certificate.SharedKeys.v12427, maskMove80), (EN.Certificate.SharedKeys.v12510, maskMove68), (EN.Certificate.SharedKeys.v13029, maskMove81), (EN.Certificate.SharedKeys.v13388, maskMove70), (EN.Certificate.SharedKeys.v13029, maskMove82), (EN.Certificate.SharedKeys.v13388, maskMove72), (EN.Certificate.SharedKeys.v14535, maskMove83), (EN.Certificate.SharedKeys.v14596, maskMove74)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨207, (1, 4), (1, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-305483) 67108864, #[(⟨5, 207, 6, 6, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 6, 6, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 761, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5911, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 12, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 12, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 11, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 11, 11, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02503, maskMove84), (EN.Certificate.SharedKeys.v06205, maskMove85), (EN.Certificate.SharedKeys.v07406, maskMove61), (EN.Certificate.SharedKeys.v09738, maskMove77), (EN.Certificate.SharedKeys.v10210, maskMove62), (EN.Certificate.SharedKeys.v12411, maskMove86), (EN.Certificate.SharedKeys.v12500, maskMove65), (EN.Certificate.SharedKeys.v12990, maskMove79), (EN.Certificate.SharedKeys.v13349, maskMove66), (EN.Certificate.SharedKeys.v09738, maskMove87), (EN.Certificate.SharedKeys.v10210, maskMove69), (EN.Certificate.SharedKeys.v13029, maskMove81), (EN.Certificate.SharedKeys.v13388, maskMove70), (EN.Certificate.SharedKeys.v12990, maskMove88), (EN.Certificate.SharedKeys.v13349, maskMove73), (EN.Certificate.SharedKeys.v14535, maskMove83), (EN.Certificate.SharedKeys.v14596, maskMove74)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-305483) 67108864, #[(⟨5, 207, 6, 6, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 6, 6, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 761, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5911, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 12, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 12, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 11, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 11, 11, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨207, (1, 4), (1, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-529439) 67108864, #[(⟨5, 207, 6, 6, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 6, 6, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 761, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 12, 12, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 12, 12, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 11, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 11, 11, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02502, maskMove75), (EN.Certificate.SharedKeys.v06110, maskMove76), (EN.Certificate.SharedKeys.v07390, maskMove60), (EN.Certificate.SharedKeys.v09738, maskMove77), (EN.Certificate.SharedKeys.v10210, maskMove62), (EN.Certificate.SharedKeys.v09738, maskMove78), (EN.Certificate.SharedKeys.v10210, maskMove64), (EN.Certificate.SharedKeys.v12990, maskMove79), (EN.Certificate.SharedKeys.v13349, maskMove66), (EN.Certificate.SharedKeys.v12427, maskMove80), (EN.Certificate.SharedKeys.v12510, maskMove68), (EN.Certificate.SharedKeys.v13029, maskMove81), (EN.Certificate.SharedKeys.v13388, maskMove70), (EN.Certificate.SharedKeys.v13029, maskMove82), (EN.Certificate.SharedKeys.v13388, maskMove72), (EN.Certificate.SharedKeys.v14535, maskMove83), (EN.Certificate.SharedKeys.v14596, maskMove74)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨671, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-251025) 16777216, #[(⟨6, 671, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2879, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39487, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39487, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 41983, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42047, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42111, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 42431, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42431, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43007, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04899, maskMove50), (EN.Certificate.SharedKeys.v16212, maskMove89), (EN.Certificate.SharedKeys.v16855, maskMove2), (EN.Certificate.SharedKeys.v16858, maskMove35), (EN.Certificate.SharedKeys.v18372, maskMove4), (EN.Certificate.SharedKeys.v16858, maskMove90), (EN.Certificate.SharedKeys.v18372, maskMove6), (EN.Certificate.SharedKeys.v21748, maskMove37), (EN.Certificate.SharedKeys.v22476, maskMove8), (EN.Certificate.SharedKeys.v16855, maskMove91), (EN.Certificate.SharedKeys.v21750, maskMove10), (EN.Certificate.SharedKeys.v18372, maskMove39), (EN.Certificate.SharedKeys.v22482, maskMove12), (EN.Certificate.SharedKeys.v18372, maskMove92), (EN.Certificate.SharedKeys.v22482, maskMove14), (EN.Certificate.SharedKeys.v22476, maskMove41), (EN.Certificate.SharedKeys.v24453, maskMove16), (EN.Certificate.SharedKeys.v24460, maskMove93), (EN.Certificate.SharedKeys.v24623, maskMove18), (EN.Certificate.SharedKeys.v24626, maskMove43), (EN.Certificate.SharedKeys.v25053, maskMove20), (EN.Certificate.SharedKeys.v24626, maskMove54), (EN.Certificate.SharedKeys.v25053, maskMove22), (EN.Certificate.SharedKeys.v25307, maskMove45), (EN.Certificate.SharedKeys.v25583, maskMove24), (EN.Certificate.SharedKeys.v24623, maskMove56), (EN.Certificate.SharedKeys.v25309, maskMove26), (EN.Certificate.SharedKeys.v25053, maskMove47), (EN.Certificate.SharedKeys.v25585, maskMove28), (EN.Certificate.SharedKeys.v25053, maskMove58), (EN.Certificate.SharedKeys.v25585, maskMove30), (EN.Certificate.SharedKeys.v25583, maskMove49), (EN.Certificate.SharedKeys.v25618, maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨671, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (251505) 33554432, #[(⟨6, 671, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2863, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39549, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 41982, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42495, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43006, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04897, maskMove0), (EN.Certificate.SharedKeys.v16767, maskMove1), (EN.Certificate.SharedKeys.v16855, maskMove2), (EN.Certificate.SharedKeys.v18275, maskMove3), (EN.Certificate.SharedKeys.v18372, maskMove4), (EN.Certificate.SharedKeys.v18275, maskMove5), (EN.Certificate.SharedKeys.v18372, maskMove6), (EN.Certificate.SharedKeys.v22389, maskMove7), (EN.Certificate.SharedKeys.v22476, maskMove8), (EN.Certificate.SharedKeys.v21729, maskMove9), (EN.Certificate.SharedKeys.v21750, maskMove10), (EN.Certificate.SharedKeys.v22395, maskMove11), (EN.Certificate.SharedKeys.v22482, maskMove12), (EN.Certificate.SharedKeys.v22395, maskMove13), (EN.Certificate.SharedKeys.v22482, maskMove14), (EN.Certificate.SharedKeys.v24429, maskMove15), (EN.Certificate.SharedKeys.v24453, maskMove16), (EN.Certificate.SharedKeys.v24593, maskMove17), (EN.Certificate.SharedKeys.v24623, maskMove18), (EN.Certificate.SharedKeys.v25015, maskMove19), (EN.Certificate.SharedKeys.v25053, maskMove20), (EN.Certificate.SharedKeys.v25015, maskMove21), (EN.Certificate.SharedKeys.v25053, maskMove22), (EN.Certificate.SharedKeys.v25525, maskMove23), (EN.Certificate.SharedKeys.v25583, maskMove24), (EN.Certificate.SharedKeys.v25269, maskMove25), (EN.Certificate.SharedKeys.v25309, maskMove26), (EN.Certificate.SharedKeys.v25527, maskMove27), (EN.Certificate.SharedKeys.v25585, maskMove28), (EN.Certificate.SharedKeys.v25527, maskMove29), (EN.Certificate.SharedKeys.v25585, maskMove30), (EN.Certificate.SharedKeys.v25599, maskMove31), (EN.Certificate.SharedKeys.v25618, maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex1 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨671, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-47227) 16777216, #[(⟨6, 671, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2863, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39479, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39549, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42430, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42495, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43006, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04898, maskMove33), (EN.Certificate.SharedKeys.v16772, maskMove34), (EN.Certificate.SharedKeys.v16858, maskMove35), (EN.Certificate.SharedKeys.v18275, maskMove3), (EN.Certificate.SharedKeys.v18372, maskMove4), (EN.Certificate.SharedKeys.v21726, maskMove36), (EN.Certificate.SharedKeys.v21748, maskMove37), (EN.Certificate.SharedKeys.v22389, maskMove7), (EN.Certificate.SharedKeys.v22476, maskMove8), (EN.Certificate.SharedKeys.v18275, maskMove38), (EN.Certificate.SharedKeys.v18372, maskMove39), (EN.Certificate.SharedKeys.v22395, maskMove11), (EN.Certificate.SharedKeys.v22482, maskMove12), (EN.Certificate.SharedKeys.v22389, maskMove40), (EN.Certificate.SharedKeys.v22476, maskMove41), (EN.Certificate.SharedKeys.v24429, maskMove15), (EN.Certificate.SharedKeys.v24453, maskMove16), (EN.Certificate.SharedKeys.v24598, maskMove42), (EN.Certificate.SharedKeys.v24626, maskMove43), (EN.Certificate.SharedKeys.v25015, maskMove19), (EN.Certificate.SharedKeys.v25053, maskMove20), (EN.Certificate.SharedKeys.v25267, maskMove44), (EN.Certificate.SharedKeys.v25307, maskMove45), (EN.Certificate.SharedKeys.v25525, maskMove23), (EN.Certificate.SharedKeys.v25583, maskMove24), (EN.Certificate.SharedKeys.v25015, maskMove46), (EN.Certificate.SharedKeys.v25053, maskMove47), (EN.Certificate.SharedKeys.v25527, maskMove27), (EN.Certificate.SharedKeys.v25585, maskMove28), (EN.Certificate.SharedKeys.v25525, maskMove48), (EN.Certificate.SharedKeys.v25583, maskMove49), (EN.Certificate.SharedKeys.v25599, maskMove31), (EN.Certificate.SharedKeys.v25618, maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex2 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-47227) 16777216, #[(⟨6, 671, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2863, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39479, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39549, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42430, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42495, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43006, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨671, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (251505) 33554432, #[(⟨6, 671, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2863, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39549, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39549, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42495, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43006, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04897, maskMove0), (EN.Certificate.SharedKeys.v16767, maskMove1), (EN.Certificate.SharedKeys.v16855, maskMove2), (EN.Certificate.SharedKeys.v18275, maskMove3), (EN.Certificate.SharedKeys.v18372, maskMove4), (EN.Certificate.SharedKeys.v18275, maskMove5), (EN.Certificate.SharedKeys.v18372, maskMove6), (EN.Certificate.SharedKeys.v22389, maskMove7), (EN.Certificate.SharedKeys.v22476, maskMove8), (EN.Certificate.SharedKeys.v21729, maskMove9), (EN.Certificate.SharedKeys.v21750, maskMove10), (EN.Certificate.SharedKeys.v22395, maskMove11), (EN.Certificate.SharedKeys.v22482, maskMove12), (EN.Certificate.SharedKeys.v22395, maskMove13), (EN.Certificate.SharedKeys.v22482, maskMove14), (EN.Certificate.SharedKeys.v24429, maskMove15), (EN.Certificate.SharedKeys.v24453, maskMove16), (EN.Certificate.SharedKeys.v24593, maskMove17), (EN.Certificate.SharedKeys.v24623, maskMove18), (EN.Certificate.SharedKeys.v25015, maskMove19), (EN.Certificate.SharedKeys.v25053, maskMove20), (EN.Certificate.SharedKeys.v25015, maskMove21), (EN.Certificate.SharedKeys.v25053, maskMove22), (EN.Certificate.SharedKeys.v25525, maskMove23), (EN.Certificate.SharedKeys.v25583, maskMove24), (EN.Certificate.SharedKeys.v25269, maskMove25), (EN.Certificate.SharedKeys.v25309, maskMove26), (EN.Certificate.SharedKeys.v25527, maskMove27), (EN.Certificate.SharedKeys.v25585, maskMove28), (EN.Certificate.SharedKeys.v25527, maskMove29), (EN.Certificate.SharedKeys.v25585, maskMove30), (EN.Certificate.SharedKeys.v25599, maskMove31), (EN.Certificate.SharedKeys.v25618, maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨671, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-1140561) 67108864, #[(⟨6, 671, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 41953, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42047, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42111, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42109, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42111, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42238, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 42239, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 42430, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42495, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42430, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42495, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43006, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04896, maskMove50), (EN.Certificate.SharedKeys.v24144, maskMove51), (EN.Certificate.SharedKeys.v24460, maskMove93), (EN.Certificate.SharedKeys.v24593, maskMove17), (EN.Certificate.SharedKeys.v24623, maskMove18), (EN.Certificate.SharedKeys.v24598, maskMove42), (EN.Certificate.SharedKeys.v24626, maskMove43), (EN.Certificate.SharedKeys.v25015, maskMove19), (EN.Certificate.SharedKeys.v25053, maskMove20), (EN.Certificate.SharedKeys.v24598, maskMove53), (EN.Certificate.SharedKeys.v24626, maskMove54), (EN.Certificate.SharedKeys.v25015, maskMove21), (EN.Certificate.SharedKeys.v25053, maskMove22), (EN.Certificate.SharedKeys.v25267, maskMove44), (EN.Certificate.SharedKeys.v25307, maskMove45), (EN.Certificate.SharedKeys.v25525, maskMove23), (EN.Certificate.SharedKeys.v25583, maskMove24), (EN.Certificate.SharedKeys.v24593, maskMove55), (EN.Certificate.SharedKeys.v24623, maskMove56), (EN.Certificate.SharedKeys.v25269, maskMove25), (EN.Certificate.SharedKeys.v25309, maskMove26), (EN.Certificate.SharedKeys.v25015, maskMove46), (EN.Certificate.SharedKeys.v25053, maskMove47), (EN.Certificate.SharedKeys.v25527, maskMove27), (EN.Certificate.SharedKeys.v25585, maskMove28), (EN.Certificate.SharedKeys.v25015, maskMove57), (EN.Certificate.SharedKeys.v25053, maskMove58), (EN.Certificate.SharedKeys.v25527, maskMove29), (EN.Certificate.SharedKeys.v25585, maskMove30), (EN.Certificate.SharedKeys.v25525, maskMove48), (EN.Certificate.SharedKeys.v25583, maskMove49), (EN.Certificate.SharedKeys.v25599, maskMove31), (EN.Certificate.SharedKeys.v25618, maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04368
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04384

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 3
  source := 207
  destination := 207
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 4
  source := 671
  destination := 671
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 927
  destination := 927
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 4
  source := 2719
  destination := 927
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 4
  source := 2975
  destination := 1887
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 4
  source := 8863
  destination := 927
  witness := ⟨#[0, 2, 4, 1, 3, 5], #[0, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 9119
  destination := 1887
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 4
  source := 10911
  destination := 5919
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 4
  source := 11167
  destination := 5951
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 4
  source := 17055
  destination := 927
  witness := ⟨#[0, 4, 2, 3, 1, 5], #[0, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 17311
  destination := 5919
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 19103
  destination := 1887
  witness := ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 19359
  destination := 5951
  witness := ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 4
  source := 25247
  destination := 1887
  witness := ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 25503
  destination := 5951
  witness := ⟨#[0, 3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 4
  source := 27295
  destination := 5951
  witness := ⟨#[0, 5, 3, 4, 1, 2], #[0, 4, 5, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 27551
  destination := 6655
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 3
  source := 207
  destination := 207
  witness := ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 911
  destination := 761
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 2959
  destination := 1883
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 9103
  destination := 1883
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 11151
  destination := 5949
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 17295
  destination := 5911
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 19343
  destination := 5949
  witness := ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 25487
  destination := 5949
  witness := ⟨#[0, 3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 27535
  destination := 6654
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 2367
  destination := 2367
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 3391
  destination := 2879
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 18751
  destination := 2879
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 19775
  destination := 6847
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 133439
  destination := 2879
  witness := ⟨#[0, 2, 4, 1, 3, 6, 5], #[0, 3, 1, 4, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 134463
  destination := 6847
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 149823
  destination := 39487
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 150847
  destination := 39551
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 526655
  destination := 2879
  witness := ⟨#[0, 4, 2, 3, 1, 6, 5], #[0, 4, 2, 3, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 527679
  destination := 39487
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 543039
  destination := 6847
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 544063
  destination := 39551
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 657727
  destination := 6847
  witness := ⟨#[0, 4, 5, 1, 2, 6, 3], #[0, 3, 4, 6, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 658751
  destination := 39551
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 674111
  destination := 39551
  witness := ⟨#[0, 5, 3, 4, 1, 6, 2], #[0, 4, 6, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 675135
  destination := 41983
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1050943
  destination := 42047
  witness := ⟨#[0, 2, 1, 6, 5, 3, 4], #[0, 2, 1, 5, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1051967
  destination := 42111
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1067327
  destination := 42111
  witness := ⟨#[0, 3, 1, 6, 4, 5, 2], #[0, 2, 6, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1068351
  destination := 42239
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1182015
  destination := 42111
  witness := ⟨#[0, 3, 6, 1, 4, 5, 2], #[0, 3, 6, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1183039
  destination := 42239
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1198399
  destination := 42431
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1199423
  destination := 42495
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1575231
  destination := 42111
  witness := ⟨#[0, 6, 3, 4, 1, 5, 2], #[0, 4, 6, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1576255
  destination := 42431
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1591615
  destination := 42239
  witness := ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1592639
  destination := 42495
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1706303
  destination := 42239
  witness := ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1707327
  destination := 42495
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1722687
  destination := 42495
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1723711
  destination := 43007
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 671
  destination := 671
  witness := ⟨#[0, 4, 2, 3, 1, 5], #[0, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 3359
  destination := 2863
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 19743
  destination := 6843
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 134431
  destination := 6843
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 150815
  destination := 39549
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 527647
  destination := 39479
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 544031
  destination := 39549
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 658719
  destination := 39549
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 675103
  destination := 41982
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 1051935
  destination := 42109
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 1068319
  destination := 42238
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 1183007
  destination := 42238
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1199391
  destination := 42494
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1576223
  destination := 42430
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1592607
  destination := 42494
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1707295
  destination := 42494
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1723679
  destination := 43006
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1050911
  destination := 41953
  witness := ⟨#[1, 2, 3, 4, 5, 0, 6], #[5, 0, 1, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1067295
  destination := 42109
  witness := ⟨#[0, 3, 1, 6, 4, 5, 2], #[0, 2, 6, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1181983
  destination := 42109
  witness := ⟨#[0, 3, 6, 1, 4, 5, 2], #[0, 3, 6, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1198367
  destination := 42430
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1575199
  destination := 42109
  witness := ⟨#[0, 6, 3, 4, 1, 5, 2], #[0, 4, 6, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1591583
  destination := 42238
  witness := ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 1706271
  destination := 42238
  witness := ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 1722655
  destination := 42494
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 1
  source := 7
  destination := 7
  witness := ⟨#[1, 0, 2], #[1, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 2
  source := 47
  destination := 31
  witness := ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 1
  source := 7
  destination := 7
  witness := ⟨#[0, 1, 2], #[0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 2
  source := 43
  destination := 15
  witness := ⟨#[1, 2, 0, 3], #[2, 0, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 2
  source := 59
  destination := 31
  witness := ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 3
  source := 87
  destination := 59
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 3
  source := 95
  destination := 63
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 3
  source := 343
  destination := 187
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 3
  source := 351
  destination := 191
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 3
  source := 599
  destination := 221
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 3
  source := 607
  destination := 223
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 3
  source := 855
  destination := 254
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 3
  source := 863
  destination := 255
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨207, (1, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-494945) 67108864, #[(⟨5, 207, 6, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 6, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 1887, 8, 10, #[1, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 5919, 8, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 8, 12, #[1, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 6655, 11, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02512, maskMove0), (EN.Certificate.SharedKeys.v04903, maskMove1), (EN.Certificate.SharedKeys.v07401, maskMove2), (EN.Certificate.SharedKeys.v07401, maskMove3), (EN.Certificate.SharedKeys.v10215, maskMove4), (EN.Certificate.SharedKeys.v07401, maskMove5), (EN.Certificate.SharedKeys.v10215, maskMove6), (EN.Certificate.SharedKeys.v12505, maskMove7), (EN.Certificate.SharedKeys.v13362, maskMove8), (EN.Certificate.SharedKeys.v07401, maskMove9), (EN.Certificate.SharedKeys.v12505, maskMove10), (EN.Certificate.SharedKeys.v10215, maskMove11), (EN.Certificate.SharedKeys.v13362, maskMove12), (EN.Certificate.SharedKeys.v10215, maskMove13), (EN.Certificate.SharedKeys.v13362, maskMove14), (EN.Certificate.SharedKeys.v13362, maskMove15), (EN.Certificate.SharedKeys.v14599, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨207, (1, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-354287) 33554432, #[(⟨5, 207, 6, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 6, 7, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 761, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 8, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 8, 12, #[1, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 5951, 8, 12, #[1, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 5911, 8, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 8, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 11, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 11, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02511, maskMove17), (EN.Certificate.SharedKeys.v06135, maskMove18), (EN.Certificate.SharedKeys.v07401, maskMove2), (EN.Certificate.SharedKeys.v09743, maskMove19), (EN.Certificate.SharedKeys.v10215, maskMove4), (EN.Certificate.SharedKeys.v09743, maskMove20), (EN.Certificate.SharedKeys.v10215, maskMove6), (EN.Certificate.SharedKeys.v13003, maskMove21), (EN.Certificate.SharedKeys.v13362, maskMove8), (EN.Certificate.SharedKeys.v12416, maskMove22), (EN.Certificate.SharedKeys.v12505, maskMove10), (EN.Certificate.SharedKeys.v13003, maskMove23), (EN.Certificate.SharedKeys.v13362, maskMove12), (EN.Certificate.SharedKeys.v13003, maskMove24), (EN.Certificate.SharedKeys.v13362, maskMove14), (EN.Certificate.SharedKeys.v14538, maskMove25), (EN.Certificate.SharedKeys.v14599, maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨207, (1, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-354287) 33554432, #[(⟨5, 207, 6, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 6, 7, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 761, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 8, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5911, 8, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 8, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 8, 12, #[1, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 5951, 8, 12, #[1, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 6654, 11, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 11, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02511, maskMove17), (EN.Certificate.SharedKeys.v06135, maskMove18), (EN.Certificate.SharedKeys.v07401, maskMove2), (EN.Certificate.SharedKeys.v09743, maskMove19), (EN.Certificate.SharedKeys.v10215, maskMove4), (EN.Certificate.SharedKeys.v09743, maskMove20), (EN.Certificate.SharedKeys.v10215, maskMove6), (EN.Certificate.SharedKeys.v13003, maskMove21), (EN.Certificate.SharedKeys.v13362, maskMove8), (EN.Certificate.SharedKeys.v12416, maskMove22), (EN.Certificate.SharedKeys.v12505, maskMove10), (EN.Certificate.SharedKeys.v13003, maskMove23), (EN.Certificate.SharedKeys.v13362, maskMove12), (EN.Certificate.SharedKeys.v13003, maskMove24), (EN.Certificate.SharedKeys.v13362, maskMove14), (EN.Certificate.SharedKeys.v14538, maskMove25), (EN.Certificate.SharedKeys.v14599, maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-354287) 33554432, #[(⟨5, 207, 6, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 6, 7, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 761, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 8, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5911, 8, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 8, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 8, 12, #[1, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 5951, 8, 12, #[1, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 6654, 11, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 11, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨207, (1, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-354287) 33554432, #[(⟨5, 207, 6, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 6, 7, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 761, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 8, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 8, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 8, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 8, 12, #[1, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 5951, 8, 12, #[1, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 6654, 11, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 11, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02511, maskMove17), (EN.Certificate.SharedKeys.v06135, maskMove18), (EN.Certificate.SharedKeys.v07401, maskMove2), (EN.Certificate.SharedKeys.v09743, maskMove19), (EN.Certificate.SharedKeys.v10215, maskMove4), (EN.Certificate.SharedKeys.v09743, maskMove20), (EN.Certificate.SharedKeys.v10215, maskMove6), (EN.Certificate.SharedKeys.v13003, maskMove21), (EN.Certificate.SharedKeys.v13362, maskMove8), (EN.Certificate.SharedKeys.v12416, maskMove22), (EN.Certificate.SharedKeys.v12505, maskMove10), (EN.Certificate.SharedKeys.v13003, maskMove23), (EN.Certificate.SharedKeys.v13362, maskMove12), (EN.Certificate.SharedKeys.v13003, maskMove24), (EN.Certificate.SharedKeys.v13362, maskMove14), (EN.Certificate.SharedKeys.v14538, maskMove25), (EN.Certificate.SharedKeys.v14599, maskMove16)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨671, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-228513) 67108864, #[(⟨6, 671, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 6847, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39487, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 41983, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42047, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 42239, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 42431, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42495, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 43007, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04903, maskMove1), (EN.Certificate.SharedKeys.v16213, maskMove26), (EN.Certificate.SharedKeys.v16857, maskMove27), (EN.Certificate.SharedKeys.v16857, maskMove28), (EN.Certificate.SharedKeys.v18373, maskMove29), (EN.Certificate.SharedKeys.v16857, maskMove30), (EN.Certificate.SharedKeys.v18373, maskMove31), (EN.Certificate.SharedKeys.v21749, maskMove32), (EN.Certificate.SharedKeys.v22478, maskMove33), (EN.Certificate.SharedKeys.v16857, maskMove34), (EN.Certificate.SharedKeys.v21749, maskMove35), (EN.Certificate.SharedKeys.v18373, maskMove36), (EN.Certificate.SharedKeys.v22478, maskMove37), (EN.Certificate.SharedKeys.v18373, maskMove38), (EN.Certificate.SharedKeys.v22478, maskMove39), (EN.Certificate.SharedKeys.v22478, maskMove40), (EN.Certificate.SharedKeys.v24454, maskMove41), (EN.Certificate.SharedKeys.v24461, maskMove42), (EN.Certificate.SharedKeys.v24625, maskMove43), (EN.Certificate.SharedKeys.v24625, maskMove44), (EN.Certificate.SharedKeys.v25054, maskMove45), (EN.Certificate.SharedKeys.v24625, maskMove46), (EN.Certificate.SharedKeys.v25054, maskMove47), (EN.Certificate.SharedKeys.v25308, maskMove48), (EN.Certificate.SharedKeys.v25584, maskMove49), (EN.Certificate.SharedKeys.v24625, maskMove50), (EN.Certificate.SharedKeys.v25308, maskMove51), (EN.Certificate.SharedKeys.v25054, maskMove52), (EN.Certificate.SharedKeys.v25584, maskMove53), (EN.Certificate.SharedKeys.v25054, maskMove54), (EN.Certificate.SharedKeys.v25584, maskMove55), (EN.Certificate.SharedKeys.v25584, maskMove56), (EN.Certificate.SharedKeys.v25619, maskMove57)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨671, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-256049) 67108864, #[(⟨6, 671, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2863, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39549, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 39551, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 39479, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 42495, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 42430, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43006, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04902, maskMove58), (EN.Certificate.SharedKeys.v16769, maskMove59), (EN.Certificate.SharedKeys.v16857, maskMove27), (EN.Certificate.SharedKeys.v18276, maskMove60), (EN.Certificate.SharedKeys.v18373, maskMove29), (EN.Certificate.SharedKeys.v18276, maskMove61), (EN.Certificate.SharedKeys.v18373, maskMove31), (EN.Certificate.SharedKeys.v22391, maskMove62), (EN.Certificate.SharedKeys.v22478, maskMove33), (EN.Certificate.SharedKeys.v21727, maskMove63), (EN.Certificate.SharedKeys.v21749, maskMove35), (EN.Certificate.SharedKeys.v22391, maskMove64), (EN.Certificate.SharedKeys.v22478, maskMove37), (EN.Certificate.SharedKeys.v22391, maskMove65), (EN.Certificate.SharedKeys.v22478, maskMove39), (EN.Certificate.SharedKeys.v24430, maskMove66), (EN.Certificate.SharedKeys.v24454, maskMove41), (EN.Certificate.SharedKeys.v24595, maskMove67), (EN.Certificate.SharedKeys.v24625, maskMove43), (EN.Certificate.SharedKeys.v25016, maskMove68), (EN.Certificate.SharedKeys.v25054, maskMove45), (EN.Certificate.SharedKeys.v25016, maskMove69), (EN.Certificate.SharedKeys.v25054, maskMove47), (EN.Certificate.SharedKeys.v25526, maskMove70), (EN.Certificate.SharedKeys.v25584, maskMove49), (EN.Certificate.SharedKeys.v25268, maskMove71), (EN.Certificate.SharedKeys.v25308, maskMove51), (EN.Certificate.SharedKeys.v25526, maskMove72), (EN.Certificate.SharedKeys.v25584, maskMove53), (EN.Certificate.SharedKeys.v25526, maskMove73), (EN.Certificate.SharedKeys.v25584, maskMove55), (EN.Certificate.SharedKeys.v25600, maskMove74), (EN.Certificate.SharedKeys.v25619, maskMove57)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex1 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨671, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-256049) 67108864, #[(⟨6, 671, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2863, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39479, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 39551, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 41982, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42430, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 42495, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 43006, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04902, maskMove58), (EN.Certificate.SharedKeys.v16769, maskMove59), (EN.Certificate.SharedKeys.v16857, maskMove27), (EN.Certificate.SharedKeys.v18276, maskMove60), (EN.Certificate.SharedKeys.v18373, maskMove29), (EN.Certificate.SharedKeys.v18276, maskMove61), (EN.Certificate.SharedKeys.v18373, maskMove31), (EN.Certificate.SharedKeys.v22391, maskMove62), (EN.Certificate.SharedKeys.v22478, maskMove33), (EN.Certificate.SharedKeys.v21727, maskMove63), (EN.Certificate.SharedKeys.v21749, maskMove35), (EN.Certificate.SharedKeys.v22391, maskMove64), (EN.Certificate.SharedKeys.v22478, maskMove37), (EN.Certificate.SharedKeys.v22391, maskMove65), (EN.Certificate.SharedKeys.v22478, maskMove39), (EN.Certificate.SharedKeys.v24430, maskMove66), (EN.Certificate.SharedKeys.v24454, maskMove41), (EN.Certificate.SharedKeys.v24595, maskMove67), (EN.Certificate.SharedKeys.v24625, maskMove43), (EN.Certificate.SharedKeys.v25016, maskMove68), (EN.Certificate.SharedKeys.v25054, maskMove45), (EN.Certificate.SharedKeys.v25016, maskMove69), (EN.Certificate.SharedKeys.v25054, maskMove47), (EN.Certificate.SharedKeys.v25526, maskMove70), (EN.Certificate.SharedKeys.v25584, maskMove49), (EN.Certificate.SharedKeys.v25268, maskMove71), (EN.Certificate.SharedKeys.v25308, maskMove51), (EN.Certificate.SharedKeys.v25526, maskMove72), (EN.Certificate.SharedKeys.v25584, maskMove53), (EN.Certificate.SharedKeys.v25526, maskMove73), (EN.Certificate.SharedKeys.v25584, maskMove55), (EN.Certificate.SharedKeys.v25600, maskMove74), (EN.Certificate.SharedKeys.v25619, maskMove57)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-256049) 67108864, #[(⟨6, 671, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2863, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39479, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 39551, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 41982, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42430, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 42495, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 43006, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨671, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-256049) 67108864, #[(⟨6, 671, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2863, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39549, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 39551, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 41982, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 42495, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 43006, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04902, maskMove58), (EN.Certificate.SharedKeys.v16769, maskMove59), (EN.Certificate.SharedKeys.v16857, maskMove27), (EN.Certificate.SharedKeys.v18276, maskMove60), (EN.Certificate.SharedKeys.v18373, maskMove29), (EN.Certificate.SharedKeys.v18276, maskMove61), (EN.Certificate.SharedKeys.v18373, maskMove31), (EN.Certificate.SharedKeys.v22391, maskMove62), (EN.Certificate.SharedKeys.v22478, maskMove33), (EN.Certificate.SharedKeys.v21727, maskMove63), (EN.Certificate.SharedKeys.v21749, maskMove35), (EN.Certificate.SharedKeys.v22391, maskMove64), (EN.Certificate.SharedKeys.v22478, maskMove37), (EN.Certificate.SharedKeys.v22391, maskMove65), (EN.Certificate.SharedKeys.v22478, maskMove39), (EN.Certificate.SharedKeys.v24430, maskMove66), (EN.Certificate.SharedKeys.v24454, maskMove41), (EN.Certificate.SharedKeys.v24595, maskMove67), (EN.Certificate.SharedKeys.v24625, maskMove43), (EN.Certificate.SharedKeys.v25016, maskMove68), (EN.Certificate.SharedKeys.v25054, maskMove45), (EN.Certificate.SharedKeys.v25016, maskMove69), (EN.Certificate.SharedKeys.v25054, maskMove47), (EN.Certificate.SharedKeys.v25526, maskMove70), (EN.Certificate.SharedKeys.v25584, maskMove49), (EN.Certificate.SharedKeys.v25268, maskMove71), (EN.Certificate.SharedKeys.v25308, maskMove51), (EN.Certificate.SharedKeys.v25526, maskMove72), (EN.Certificate.SharedKeys.v25584, maskMove53), (EN.Certificate.SharedKeys.v25526, maskMove73), (EN.Certificate.SharedKeys.v25584, maskMove55), (EN.Certificate.SharedKeys.v25600, maskMove74), (EN.Certificate.SharedKeys.v25619, maskMove57)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨671, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (186213) 67108864, #[(⟨6, 671, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 7, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 41953, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42047, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 42111, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 42238, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 42239, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 42430, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42431, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 42495, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 43006, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04901, maskMove1), (EN.Certificate.SharedKeys.v24145, maskMove75), (EN.Certificate.SharedKeys.v24461, maskMove42), (EN.Certificate.SharedKeys.v24595, maskMove67), (EN.Certificate.SharedKeys.v24625, maskMove43), (EN.Certificate.SharedKeys.v24595, maskMove76), (EN.Certificate.SharedKeys.v24625, maskMove44), (EN.Certificate.SharedKeys.v25016, maskMove68), (EN.Certificate.SharedKeys.v25054, maskMove45), (EN.Certificate.SharedKeys.v24595, maskMove77), (EN.Certificate.SharedKeys.v24625, maskMove46), (EN.Certificate.SharedKeys.v25016, maskMove69), (EN.Certificate.SharedKeys.v25054, maskMove47), (EN.Certificate.SharedKeys.v25268, maskMove78), (EN.Certificate.SharedKeys.v25308, maskMove48), (EN.Certificate.SharedKeys.v25526, maskMove70), (EN.Certificate.SharedKeys.v25584, maskMove49), (EN.Certificate.SharedKeys.v24595, maskMove79), (EN.Certificate.SharedKeys.v24625, maskMove50), (EN.Certificate.SharedKeys.v25268, maskMove71), (EN.Certificate.SharedKeys.v25308, maskMove51), (EN.Certificate.SharedKeys.v25016, maskMove80), (EN.Certificate.SharedKeys.v25054, maskMove52), (EN.Certificate.SharedKeys.v25526, maskMove72), (EN.Certificate.SharedKeys.v25584, maskMove53), (EN.Certificate.SharedKeys.v25016, maskMove81), (EN.Certificate.SharedKeys.v25054, maskMove54), (EN.Certificate.SharedKeys.v25526, maskMove73), (EN.Certificate.SharedKeys.v25584, maskMove55), (EN.Certificate.SharedKeys.v25526, maskMove82), (EN.Certificate.SharedKeys.v25584, maskMove56), (EN.Certificate.SharedKeys.v25600, maskMove74), (EN.Certificate.SharedKeys.v25619, maskMove57)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex5 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 1), #[1, 1, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-197953) 67108864, #[(⟨3, 7, 0, 0, #[1, 1, 1]⟩, 1), (⟨3, 7, 0, 0, #[1, 2, 1]⟩, -1), (⟨4, 15, 0, 0, #[1, 1, 1, 0]⟩, -1), (⟨4, 31, 0, 0, #[1, 1, 0, 1]⟩, -1), (⟨4, 31, 1, 1, #[1, 1, 1, 0]⟩, -1), (⟨4, 63, 0, 0, #[1, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00088, maskMove83), (EN.Certificate.SharedKeys.v00297, maskMove84), (EN.Certificate.SharedKeys.v00538, maskMove85), (EN.Certificate.SharedKeys.v00603, maskMove86), (EN.Certificate.SharedKeys.v00691, maskMove87)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-197953) 67108864, #[(⟨3, 7, 0, 0, #[1, 1, 1]⟩, 1), (⟨3, 7, 0, 0, #[1, 2, 1]⟩, -1), (⟨4, 15, 0, 0, #[1, 1, 1, 0]⟩, -1), (⟨4, 31, 0, 0, #[1, 1, 0, 1]⟩, -1), (⟨4, 31, 1, 1, #[1, 1, 1, 0]⟩, -1), (⟨4, 63, 0, 0, #[1, 1, 0, 1]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 1), #[1, 1, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-1485825) 67108864, #[(⟨3, 7, 0, 0, #[1, 1, 1]⟩, 1), (⟨3, 7, 0, 0, #[1, 1, 2]⟩, -1), (⟨4, 15, 3, 3, #[1, 1, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[1, 1, 1, 0]⟩, -2), (⟨4, 63, 0, 0, #[1, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00086, maskMove88), (EN.Certificate.SharedKeys.v00465, maskMove89), (EN.Certificate.SharedKeys.v00603, maskMove86), (EN.Certificate.SharedKeys.v00603, maskMove90), (EN.Certificate.SharedKeys.v00691, maskMove87)]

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
  replayPatternAt 2 ⟨15, (1, 2), (1, 2), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-71957) 33554432, #[(⟨4, 15, 3, 3, #[0, 1, 1, 0]⟩, 1), (⟨4, 15, 3, 3, #[0, 1, 2, 0]⟩, -1), (⟨5, 59, 1, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 4, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 63, 4, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 191, 4, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 7, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 255, 7, 7, #[0, 0, 1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00458, maskMove91), (EN.Certificate.SharedKeys.v01180, maskMove92), (EN.Certificate.SharedKeys.v01670, maskMove93), (EN.Certificate.SharedKeys.v02212, maskMove94), (EN.Certificate.SharedKeys.v02398, maskMove95), (EN.Certificate.SharedKeys.v02733, maskMove96), (EN.Certificate.SharedKeys.v03066, maskMove97), (EN.Certificate.SharedKeys.v03268, maskMove98), (EN.Certificate.SharedKeys.v03514, maskMove99)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-71957) 33554432, #[(⟨4, 15, 3, 3, #[0, 1, 1, 0]⟩, 1), (⟨4, 15, 3, 3, #[0, 1, 2, 0]⟩, -1), (⟨5, 59, 1, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 4, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 63, 4, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 191, 4, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 7, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 255, 7, 7, #[0, 0, 1, 1, 0]⟩, -1)]⟩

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

end EN.Certificate.ReplayDegreeRows.Rows04384
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04400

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
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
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
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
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
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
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
  source := 599
  destination := 221
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 3
  source := 791
  destination := 221
  witness := ⟨#[1, 4, 0, 2, 3], #[2, 0, 3, 4, 1]⟩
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
  source := 87
  destination := 59
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 3
  source := 95
  destination := 63
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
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
  source := 351
  destination := 191
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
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
  source := 799
  destination := 223
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 3
  source := 279
  destination := 59
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 3
  source := 791
  destination := 221
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 3
  source := 59
  destination := 59
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 2155
  destination := 691
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 2171
  destination := 695
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 2411
  destination := 695
  witness := ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 2427
  destination := 759
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 10347
  destination := 1749
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 10363
  destination := 1751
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
  source := 10619
  destination := 1783
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 18539
  destination := 1749
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 4
  source := 18555
  destination := 1781
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 4
  source := 18795
  destination := 1751
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 4
  source := 18811
  destination := 1783
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 4
  source := 26731
  destination := 1916
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 4
  source := 26747
  destination := 1917
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 4
  source := 26987
  destination := 1917
  witness := ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 4
  source := 27003
  destination := 1919
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 4
  source := 123
  destination := 123
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 4
  source := 379
  destination := 247
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 4
  source := 8315
  destination := 701
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 4
  source := 8571
  destination := 763
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 4
  source := 16507
  destination := 761
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 4
  source := 16763
  destination := 763
  witness := ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 4
  source := 24699
  destination := 1883
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 4
  source := 24955
  destination := 1915
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 4
  source := 363
  destination := 123
  witness := ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 4
  source := 8555
  destination := 761
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 4
  source := 16747
  destination := 701
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 4
  source := 24939
  destination := 1883
  witness := ⟨#[1, 0, 5, 4, 3, 2], #[1, 0, 5, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 4
  source := 8299
  destination := 694
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 4
  source := 24683
  destination := 1881
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 4
  source := 16491
  destination := 694
  witness := ⟨#[2, 0, 3, 5, 1, 4], #[1, 4, 0, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 3
  source := 59
  destination := 59
  witness := ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 4
  source := 379
  destination := 247
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 2427
  destination := 759
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 4
  source := 24699
  destination := 1883
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 4
  source := 24955
  destination := 1915
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 2155
  destination := 691
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 10347
  destination := 1749
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 2 ⟨15, (1, 2), (1, 2), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-42607) 8388608, #[(⟨4, 15, 3, 3, #[0, 1, 1, 0]⟩, 1), (⟨4, 15, 3, 3, #[1, 1, 1, 0]⟩, -1), (⟨5, 31, 4, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 63, 4, 4, #[0, 1, 1, 0, 0]⟩, -2), (⟨5, 191, 4, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 207, 6, 6, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 223, 6, 6, #[0, 1, 0, 0, 1]⟩, -2), (⟨5, 255, 7, 7, #[0, 0, 1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00465, maskMove0), (EN.Certificate.SharedKeys.v00992, maskMove1), (EN.Certificate.SharedKeys.v01670, maskMove2), (EN.Certificate.SharedKeys.v01670, maskMove3), (EN.Certificate.SharedKeys.v02398, maskMove4), (EN.Certificate.SharedKeys.v02500, maskMove5), (EN.Certificate.SharedKeys.v03066, maskMove6), (EN.Certificate.SharedKeys.v03066, maskMove7), (EN.Certificate.SharedKeys.v03514, maskMove8)]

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
  replayPatternAt 2 ⟨15, (1, 2), (1, 2), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-1553325) 67108864, #[(⟨4, 15, 3, 3, #[0, 1, 1, 0]⟩, 1), (⟨4, 15, 3, 3, #[0, 1, 1, 1]⟩, -1), (⟨5, 185, 7, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 221, 3, 3, #[1, 0, 0, 0, 1]⟩, -2), (⟨5, 254, 7, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 207, 6, 6, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 223, 6, 6, #[0, 1, 0, 0, 1]⟩, -2), (⟨5, 255, 7, 7, #[0, 0, 1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00457, maskMove0), (EN.Certificate.SharedKeys.v02018, maskMove9), (EN.Certificate.SharedKeys.v02500, maskMove5), (EN.Certificate.SharedKeys.v02733, maskMove10), (EN.Certificate.SharedKeys.v03066, maskMove6), (EN.Certificate.SharedKeys.v02733, maskMove11), (EN.Certificate.SharedKeys.v03066, maskMove7), (EN.Certificate.SharedKeys.v03268, maskMove12), (EN.Certificate.SharedKeys.v03514, maskMove8)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 1), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-1166475) 67108864, #[(⟨4, 15, 0, 0, #[0, 1, 1, 0]⟩, 1), (⟨4, 15, 0, 0, #[0, 2, 1, 0]⟩, -1), (⟨5, 59, 0, 0, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 63, 0, 0, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 187, 0, 0, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 0, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 221, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00287, maskMove0), (EN.Certificate.SharedKeys.v01117, maskMove13), (EN.Certificate.SharedKeys.v01455, maskMove14), (EN.Certificate.SharedKeys.v02041, maskMove15), (EN.Certificate.SharedKeys.v02285, maskMove16), (EN.Certificate.SharedKeys.v02560, maskMove17), (EN.Certificate.SharedKeys.v02796, maskMove6), (EN.Certificate.SharedKeys.v03097, maskMove12), (EN.Certificate.SharedKeys.v03343, maskMove8)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 1), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-2565) 131072, #[(⟨4, 15, 0, 0, #[0, 1, 1, 0]⟩, 1), (⟨4, 15, 0, 0, #[1, 1, 1, 0]⟩, -1), (⟨5, 31, 0, 0, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 63, 0, 0, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 63, 1, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 0, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 207, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00297, maskMove0), (EN.Certificate.SharedKeys.v00885, maskMove1), (EN.Certificate.SharedKeys.v01455, maskMove14), (EN.Certificate.SharedKeys.v01533, maskMove3), (EN.Certificate.SharedKeys.v02285, maskMove16), (EN.Certificate.SharedKeys.v02428, maskMove5), (EN.Certificate.SharedKeys.v02796, maskMove6), (EN.Certificate.SharedKeys.v02932, maskMove18), (EN.Certificate.SharedKeys.v03343, maskMove8)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 1), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (228621) 67108864, #[(⟨4, 15, 0, 0, #[0, 1, 1, 0]⟩, 1), (⟨4, 15, 0, 0, #[0, 1, 2, 0]⟩, -1), (⟨5, 59, 1, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 0, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 63, 1, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 191, 0, 0, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00284, maskMove0), (EN.Certificate.SharedKeys.v01175, maskMove19), (EN.Certificate.SharedKeys.v01533, maskMove3), (EN.Certificate.SharedKeys.v02041, maskMove15), (EN.Certificate.SharedKeys.v02285, maskMove16), (EN.Certificate.SharedKeys.v02728, maskMove20), (EN.Certificate.SharedKeys.v02932, maskMove18), (EN.Certificate.SharedKeys.v03097, maskMove12), (EN.Certificate.SharedKeys.v03343, maskMove8)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 1), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (906081) 67108864, #[(⟨4, 15, 0, 0, #[0, 1, 1, 0]⟩, 1), (⟨4, 15, 0, 0, #[0, 1, 1, 1]⟩, -1), (⟨5, 185, 4, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 221, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 207, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 221, 3, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00283, maskMove0), (EN.Certificate.SharedKeys.v01962, maskMove9), (EN.Certificate.SharedKeys.v02428, maskMove5), (EN.Certificate.SharedKeys.v02560, maskMove17), (EN.Certificate.SharedKeys.v02796, maskMove6), (EN.Certificate.SharedKeys.v02728, maskMove20), (EN.Certificate.SharedKeys.v02932, maskMove18), (EN.Certificate.SharedKeys.v03097, maskMove12), (EN.Certificate.SharedKeys.v03343, maskMove8)]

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
  replayPatternAt 3 ⟨59, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-254715) 33554432, #[(⟨5, 59, 1, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 59, 1, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 691, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 695, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 695, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 759, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1751, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1749, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1916, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01171, maskMove21), (EN.Certificate.SharedKeys.v04908, maskMove22), (EN.Certificate.SharedKeys.v05266, maskMove23), (EN.Certificate.SharedKeys.v05371, maskMove24), (EN.Certificate.SharedKeys.v05909, maskMove25), (EN.Certificate.SharedKeys.v08232, maskMove26), (EN.Certificate.SharedKeys.v08395, maskMove27), (EN.Certificate.SharedKeys.v08715, maskMove28), (EN.Certificate.SharedKeys.v08973, maskMove29), (EN.Certificate.SharedKeys.v08299, maskMove30), (EN.Certificate.SharedKeys.v08841, maskMove31), (EN.Certificate.SharedKeys.v08441, maskMove32), (EN.Certificate.SharedKeys.v09051, maskMove33), (EN.Certificate.SharedKeys.v10376, maskMove34), (EN.Certificate.SharedKeys.v10659, maskMove35), (EN.Certificate.SharedKeys.v10708, maskMove36), (EN.Certificate.SharedKeys.v10894, maskMove37)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-1537053) 67108864, #[(⟨5, 59, 1, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 59, 1, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 123, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 695, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 759, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 761, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1915, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01180, maskMove21), (EN.Certificate.SharedKeys.v04001, maskMove38), (EN.Certificate.SharedKeys.v04276, maskMove39), (EN.Certificate.SharedKeys.v05266, maskMove23), (EN.Certificate.SharedKeys.v05909, maskMove25), (EN.Certificate.SharedKeys.v05583, maskMove40), (EN.Certificate.SharedKeys.v06510, maskMove41), (EN.Certificate.SharedKeys.v08395, maskMove27), (EN.Certificate.SharedKeys.v08973, maskMove29), (EN.Certificate.SharedKeys.v06191, maskMove42), (EN.Certificate.SharedKeys.v06636, maskMove43), (EN.Certificate.SharedKeys.v08841, maskMove31), (EN.Certificate.SharedKeys.v09051, maskMove33), (EN.Certificate.SharedKeys.v09668, maskMove44), (EN.Certificate.SharedKeys.v10249, maskMove45), (EN.Certificate.SharedKeys.v10659, maskMove35), (EN.Certificate.SharedKeys.v10894, maskMove37)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-291337) 67108864, #[(⟨5, 59, 1, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 59, 1, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 123, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 695, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 759, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 761, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1915, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01175, maskMove21), (EN.Certificate.SharedKeys.v04053, maskMove46), (EN.Certificate.SharedKeys.v04276, maskMove39), (EN.Certificate.SharedKeys.v05371, maskMove24), (EN.Certificate.SharedKeys.v05909, maskMove25), (EN.Certificate.SharedKeys.v06108, maskMove47), (EN.Certificate.SharedKeys.v06510, maskMove41), (EN.Certificate.SharedKeys.v08715, maskMove28), (EN.Certificate.SharedKeys.v08973, maskMove29), (EN.Certificate.SharedKeys.v05667, maskMove48), (EN.Certificate.SharedKeys.v06636, maskMove43), (EN.Certificate.SharedKeys.v08441, maskMove32), (EN.Certificate.SharedKeys.v09051, maskMove33), (EN.Certificate.SharedKeys.v09733, maskMove49), (EN.Certificate.SharedKeys.v10249, maskMove45), (EN.Certificate.SharedKeys.v10708, maskMove36), (EN.Certificate.SharedKeys.v10894, maskMove37)]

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
  replayPatternAt 3 ⟨59, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-139129) 67108864, #[(⟨5, 59, 1, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 59, 1, 1, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 694, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1749, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 701, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 761, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1915, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01170, maskMove21), (EN.Certificate.SharedKeys.v05111, maskMove50), (EN.Certificate.SharedKeys.v05583, maskMove40), (EN.Certificate.SharedKeys.v06108, maskMove47), (EN.Certificate.SharedKeys.v06510, maskMove41), (EN.Certificate.SharedKeys.v08232, maskMove26), (EN.Certificate.SharedKeys.v08395, maskMove27), (EN.Certificate.SharedKeys.v08715, maskMove28), (EN.Certificate.SharedKeys.v08973, maskMove29), (EN.Certificate.SharedKeys.v09575, maskMove51), (EN.Certificate.SharedKeys.v09668, maskMove44), (EN.Certificate.SharedKeys.v09733, maskMove49), (EN.Certificate.SharedKeys.v10249, maskMove45), (EN.Certificate.SharedKeys.v10376, maskMove34), (EN.Certificate.SharedKeys.v10659, maskMove35), (EN.Certificate.SharedKeys.v10708, maskMove36), (EN.Certificate.SharedKeys.v10894, maskMove37)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (48829) 33554432, #[(⟨5, 59, 1, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 59, 1, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 694, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1749, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 761, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1783, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1915, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01169, maskMove21), (EN.Certificate.SharedKeys.v05209, maskMove52), (EN.Certificate.SharedKeys.v06191, maskMove42), (EN.Certificate.SharedKeys.v05667, maskMove48), (EN.Certificate.SharedKeys.v06636, maskMove43), (EN.Certificate.SharedKeys.v08299, maskMove30), (EN.Certificate.SharedKeys.v08841, maskMove31), (EN.Certificate.SharedKeys.v08441, maskMove32), (EN.Certificate.SharedKeys.v09051, maskMove33), (EN.Certificate.SharedKeys.v09575, maskMove51), (EN.Certificate.SharedKeys.v09668, maskMove44), (EN.Certificate.SharedKeys.v09733, maskMove49), (EN.Certificate.SharedKeys.v10249, maskMove45), (EN.Certificate.SharedKeys.v10376, maskMove34), (EN.Certificate.SharedKeys.v10659, maskMove35), (EN.Certificate.SharedKeys.v10708, maskMove36), (EN.Certificate.SharedKeys.v10894, maskMove37)]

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
  replayPatternAt 3 ⟨59, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (124837) 67108864, #[(⟨5, 59, 0, 0, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 59, 0, 0, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 123, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 759, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1751, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 761, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1915, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01117, maskMove53), (EN.Certificate.SharedKeys.v03970, maskMove38), (EN.Certificate.SharedKeys.v04257, maskMove54), (EN.Certificate.SharedKeys.v05217, maskMove23), (EN.Certificate.SharedKeys.v05886, maskMove55), (EN.Certificate.SharedKeys.v05492, maskMove40), (EN.Certificate.SharedKeys.v06405, maskMove41), (EN.Certificate.SharedKeys.v08340, maskMove27), (EN.Certificate.SharedKeys.v08911, maskMove29), (EN.Certificate.SharedKeys.v06071, maskMove42), (EN.Certificate.SharedKeys.v06405, maskMove43), (EN.Certificate.SharedKeys.v08659, maskMove31), (EN.Certificate.SharedKeys.v08911, maskMove33), (EN.Certificate.SharedKeys.v09613, maskMove56), (EN.Certificate.SharedKeys.v10217, maskMove57), (EN.Certificate.SharedKeys.v10624, maskMove35), (EN.Certificate.SharedKeys.v10874, maskMove37)]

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
  replayPatternAt 3 ⟨59, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (124837) 67108864, #[(⟨5, 59, 0, 0, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 59, 0, 0, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 123, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 247, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 759, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 761, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1781, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 701, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1915, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01117, maskMove53), (EN.Certificate.SharedKeys.v03970, maskMove38), (EN.Certificate.SharedKeys.v04257, maskMove54), (EN.Certificate.SharedKeys.v05217, maskMove23), (EN.Certificate.SharedKeys.v05886, maskMove55), (EN.Certificate.SharedKeys.v05492, maskMove40), (EN.Certificate.SharedKeys.v06405, maskMove41), (EN.Certificate.SharedKeys.v08340, maskMove27), (EN.Certificate.SharedKeys.v08911, maskMove29), (EN.Certificate.SharedKeys.v06071, maskMove42), (EN.Certificate.SharedKeys.v06405, maskMove43), (EN.Certificate.SharedKeys.v08659, maskMove31), (EN.Certificate.SharedKeys.v08911, maskMove33), (EN.Certificate.SharedKeys.v09613, maskMove56), (EN.Certificate.SharedKeys.v10217, maskMove57), (EN.Certificate.SharedKeys.v10624, maskMove35), (EN.Certificate.SharedKeys.v10874, maskMove37)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨59, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-708315) 67108864, #[(⟨5, 59, 0, 0, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 59, 0, 0, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 691, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 759, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1749, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1751, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1781, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1783, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1916, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1919, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01113, maskMove53), (EN.Certificate.SharedKeys.v04907, maskMove58), (EN.Certificate.SharedKeys.v05217, maskMove23), (EN.Certificate.SharedKeys.v05217, maskMove24), (EN.Certificate.SharedKeys.v05886, maskMove55), (EN.Certificate.SharedKeys.v08230, maskMove59), (EN.Certificate.SharedKeys.v08340, maskMove27), (EN.Certificate.SharedKeys.v08659, maskMove28), (EN.Certificate.SharedKeys.v08911, maskMove29), (EN.Certificate.SharedKeys.v08230, maskMove30), (EN.Certificate.SharedKeys.v08659, maskMove31), (EN.Certificate.SharedKeys.v08340, maskMove32), (EN.Certificate.SharedKeys.v08911, maskMove33), (EN.Certificate.SharedKeys.v10356, maskMove34), (EN.Certificate.SharedKeys.v10624, maskMove35), (EN.Certificate.SharedKeys.v10624, maskMove36), (EN.Certificate.SharedKeys.v10874, maskMove37)]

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
  replayPatternAt 3 ⟨59, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-128399) 33554432, #[(⟨5, 59, 0, 0, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 59, 0, 0, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 694, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 761, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1915, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1919, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01112, maskMove53), (EN.Certificate.SharedKeys.v05069, maskMove50), (EN.Certificate.SharedKeys.v05492, maskMove40), (EN.Certificate.SharedKeys.v06071, maskMove47), (EN.Certificate.SharedKeys.v06405, maskMove41), (EN.Certificate.SharedKeys.v08230, maskMove59), (EN.Certificate.SharedKeys.v08340, maskMove27), (EN.Certificate.SharedKeys.v08659, maskMove28), (EN.Certificate.SharedKeys.v08911, maskMove29), (EN.Certificate.SharedKeys.v09509, maskMove51), (EN.Certificate.SharedKeys.v09613, maskMove56), (EN.Certificate.SharedKeys.v09613, maskMove49), (EN.Certificate.SharedKeys.v10217, maskMove57), (EN.Certificate.SharedKeys.v10356, maskMove34), (EN.Certificate.SharedKeys.v10624, maskMove35), (EN.Certificate.SharedKeys.v10624, maskMove36), (EN.Certificate.SharedKeys.v10874, maskMove37)]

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
  replayPatternAt 3 ⟨59, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-128399) 33554432, #[(⟨5, 59, 0, 0, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 59, 0, 0, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 694, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 761, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1883, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1915, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1916, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1919, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01112, maskMove53), (EN.Certificate.SharedKeys.v05069, maskMove50), (EN.Certificate.SharedKeys.v05492, maskMove40), (EN.Certificate.SharedKeys.v06071, maskMove47), (EN.Certificate.SharedKeys.v06405, maskMove41), (EN.Certificate.SharedKeys.v08230, maskMove59), (EN.Certificate.SharedKeys.v08340, maskMove27), (EN.Certificate.SharedKeys.v08659, maskMove28), (EN.Certificate.SharedKeys.v08911, maskMove29), (EN.Certificate.SharedKeys.v09509, maskMove51), (EN.Certificate.SharedKeys.v09613, maskMove56), (EN.Certificate.SharedKeys.v09613, maskMove49), (EN.Certificate.SharedKeys.v10217, maskMove57), (EN.Certificate.SharedKeys.v10356, maskMove34), (EN.Certificate.SharedKeys.v10624, maskMove35), (EN.Certificate.SharedKeys.v10624, maskMove36), (EN.Certificate.SharedKeys.v10874, maskMove37)]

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

end EN.Certificate.ReplayDegreeRows.Rows04400
end
