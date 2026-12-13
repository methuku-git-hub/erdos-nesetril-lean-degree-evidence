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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part001
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663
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
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P032
public import ENReplay.Keys.P037
public import ENReplay.Keys.P038
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import ENReplay.Keys.P043
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCompact.Counts3Part000
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P001
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P022
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows04160

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 4
  source := 663
  destination := 663
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 5
  source := 526615
  destination := 2862
  witness := ⟨#[0, 4, 2, 3, 1, 6, 5], #[0, 4, 2, 3, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 526647
  destination := 2878
  witness := ⟨#[0, 4, 2, 3, 1, 6, 5], #[0, 4, 2, 3, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 527639
  destination := 39475
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 527671
  destination := 39479
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 542999
  destination := 6841
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 543031
  destination := 6845
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 544023
  destination := 39541
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 544055
  destination := 39543
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 657687
  destination := 6841
  witness := ⟨#[0, 4, 5, 1, 2, 6, 3], #[0, 3, 4, 6, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 657719
  destination := 6845
  witness := ⟨#[0, 4, 5, 1, 2, 6, 3], #[0, 3, 4, 6, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 658711
  destination := 39541
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 658743
  destination := 39543
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 674071
  destination := 39548
  witness := ⟨#[0, 5, 3, 4, 1, 6, 2], #[0, 4, 6, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 674103
  destination := 39550
  witness := ⟨#[0, 5, 3, 4, 1, 6, 2], #[0, 4, 6, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 675095
  destination := 41966
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 675127
  destination := 41967
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1575191
  destination := 42108
  witness := ⟨#[0, 6, 3, 4, 1, 5, 2], #[0, 4, 6, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1575223
  destination := 42109
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1576215
  destination := 42422
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1576247
  destination := 42423
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1591575
  destination := 42234
  witness := ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1591607
  destination := 42235
  witness := ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1592599
  destination := 42486
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1592631
  destination := 42487
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1706263
  destination := 42234
  witness := ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1706295
  destination := 42235
  witness := ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1707287
  destination := 42486
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1707319
  destination := 42487
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1722647
  destination := 42492
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1722679
  destination := 42493
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1723671
  destination := 42494
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1723703
  destination := 42495
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 1050903
  destination := 39522
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 1050935
  destination := 41953
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 1051927
  destination := 39538
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 1051959
  destination := 41955
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 1067287
  destination := 42101
  witness := ⟨#[0, 3, 1, 6, 4, 5, 2], #[0, 2, 6, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 1067319
  destination := 42103
  witness := ⟨#[0, 3, 1, 6, 4, 5, 2], #[0, 2, 6, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 1068311
  destination := 42222
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 1068343
  destination := 42223
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1181975
  destination := 42101
  witness := ⟨#[0, 3, 6, 1, 4, 5, 2], #[0, 3, 6, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1182007
  destination := 42103
  witness := ⟨#[0, 3, 6, 1, 4, 5, 2], #[0, 3, 6, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1182999
  destination := 42222
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1183031
  destination := 42223
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1198359
  destination := 42414
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1198391
  destination := 42415
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1199383
  destination := 42478
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1199415
  destination := 42479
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
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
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
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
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
  level := 4
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 319
  destination := 127
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 2111
  destination := 127
  witness := ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 2367
  destination := 639
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 8255
  destination := 671
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 8511
  destination := 703
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 10303
  destination := 703
  witness := ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 10559
  destination := 767
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 16447
  destination := 671
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 16703
  destination := 703
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 18495
  destination := 703
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 18751
  destination := 767
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 24639
  destination := 927
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 24895
  destination := 959
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 26687
  destination := 959
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 26943
  destination := 1023
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 16431
  destination := 663
  witness := ⟨#[0, 2, 3, 5, 1, 4], #[0, 4, 1, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 16687
  destination := 701
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 18479
  destination := 701
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 18735
  destination := 766
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 24623
  destination := 926
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 24879
  destination := 958
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 26671
  destination := 958
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 26927
  destination := 1022
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 303
  destination := 123
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 2351
  destination := 635
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 8495
  destination := 701
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 10543
  destination := 766
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 2095
  destination := 123
  witness := ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 10287
  destination := 701
  witness := ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 8239
  destination := 663
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 2359
  destination := 2359
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 3383
  destination := 2863
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 18743
  destination := 2875
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 19767
  destination := 6831
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 133431
  destination := 2875
  witness := ⟨#[0, 2, 4, 1, 3, 6, 5], #[0, 3, 1, 4, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 5
  source := 134455
  destination := 6831
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 5
  source := 149815
  destination := 39471
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 5
  source := 150839
  destination := 39535
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 5
  source := 1050935
  destination := 41953
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 5
  source := 3351
  destination := 2545
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 5
  source := 19735
  destination := 6827
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 5
  source := 134423
  destination := 6827
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 5
  source := 150807
  destination := 39533
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 5
  source := 18711
  destination := 2859
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 5
  source := 149783
  destination := 39463
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 5
  source := 133399
  destination := 2859
  witness := ⟨#[0, 2, 4, 1, 3, 6, 5], #[0, 3, 1, 4, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨663, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-819783) 16777216, #[(⟨6, 663, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2862, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39541, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39548, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42235, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42486, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42487, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42492, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04791, maskMove0), (EN.Certificate.SharedKeys.v16723, maskMove1), (EN.Certificate.SharedKeys.v16816, maskMove2), (EN.Certificate.SharedKeys.v21687, maskMove3), (EN.Certificate.SharedKeys.v21710, maskMove4), (EN.Certificate.SharedKeys.v18218, maskMove5), (EN.Certificate.SharedKeys.v18301, maskMove6), (EN.Certificate.SharedKeys.v22183, maskMove7), (EN.Certificate.SharedKeys.v22274, maskMove8), (EN.Certificate.SharedKeys.v18218, maskMove9), (EN.Certificate.SharedKeys.v18301, maskMove10), (EN.Certificate.SharedKeys.v22183, maskMove11), (EN.Certificate.SharedKeys.v22274, maskMove12), (EN.Certificate.SharedKeys.v22327, maskMove13), (EN.Certificate.SharedKeys.v22405, maskMove14), (EN.Certificate.SharedKeys.v24334, maskMove15), (EN.Certificate.SharedKeys.v24382, maskMove16), (EN.Certificate.SharedKeys.v24544, maskMove17), (EN.Certificate.SharedKeys.v24571, maskMove18), (EN.Certificate.SharedKeys.v25157, maskMove19), (EN.Certificate.SharedKeys.v25203, maskMove20), (EN.Certificate.SharedKeys.v24888, maskMove21), (EN.Certificate.SharedKeys.v24943, maskMove22), (EN.Certificate.SharedKeys.v25364, maskMove23), (EN.Certificate.SharedKeys.v25400, maskMove24), (EN.Certificate.SharedKeys.v24888, maskMove25), (EN.Certificate.SharedKeys.v24943, maskMove26), (EN.Certificate.SharedKeys.v25364, maskMove27), (EN.Certificate.SharedKeys.v25400, maskMove28), (EN.Certificate.SharedKeys.v25429, maskMove29), (EN.Certificate.SharedKeys.v25458, maskMove30), (EN.Certificate.SharedKeys.v25518, maskMove31), (EN.Certificate.SharedKeys.v25576, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex4 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨663, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-3015137) 67108864, #[(⟨6, 663, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39522, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41953, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42103, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42222, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42223, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42414, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42235, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42486, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42487, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42492, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04790, maskMove0), (EN.Certificate.SharedKeys.v21763, maskMove33), (EN.Certificate.SharedKeys.v24141, maskMove34), (EN.Certificate.SharedKeys.v22105, maskMove35), (EN.Certificate.SharedKeys.v24202, maskMove36), (EN.Certificate.SharedKeys.v24483, maskMove37), (EN.Certificate.SharedKeys.v24520, maskMove38), (EN.Certificate.SharedKeys.v24766, maskMove39), (EN.Certificate.SharedKeys.v24821, maskMove40), (EN.Certificate.SharedKeys.v24483, maskMove41), (EN.Certificate.SharedKeys.v24520, maskMove42), (EN.Certificate.SharedKeys.v24766, maskMove43), (EN.Certificate.SharedKeys.v24821, maskMove44), (EN.Certificate.SharedKeys.v25063, maskMove45), (EN.Certificate.SharedKeys.v25102, maskMove46), (EN.Certificate.SharedKeys.v25319, maskMove47), (EN.Certificate.SharedKeys.v25348, maskMove48), (EN.Certificate.SharedKeys.v24544, maskMove17), (EN.Certificate.SharedKeys.v24571, maskMove18), (EN.Certificate.SharedKeys.v25157, maskMove19), (EN.Certificate.SharedKeys.v25203, maskMove20), (EN.Certificate.SharedKeys.v24888, maskMove21), (EN.Certificate.SharedKeys.v24943, maskMove22), (EN.Certificate.SharedKeys.v25364, maskMove23), (EN.Certificate.SharedKeys.v25400, maskMove24), (EN.Certificate.SharedKeys.v24888, maskMove25), (EN.Certificate.SharedKeys.v24943, maskMove26), (EN.Certificate.SharedKeys.v25364, maskMove27), (EN.Certificate.SharedKeys.v25400, maskMove28), (EN.Certificate.SharedKeys.v25429, maskMove29), (EN.Certificate.SharedKeys.v25458, maskMove30), (EN.Certificate.SharedKeys.v25518, maskMove31), (EN.Certificate.SharedKeys.v25576, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex5 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 3), #[1, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-389983) 33554432, #[(⟨4, 15, 0, 2, #[1, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 2, #[2, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00358, maskMove49), (EN.Certificate.SharedKeys.v00919, maskMove50), (EN.Certificate.SharedKeys.v01494, maskMove51), (EN.Certificate.SharedKeys.v01572, maskMove52), (EN.Certificate.SharedKeys.v02319, maskMove53), (EN.Certificate.SharedKeys.v02445, maskMove54), (EN.Certificate.SharedKeys.v02834, maskMove55), (EN.Certificate.SharedKeys.v02954, maskMove56), (EN.Certificate.SharedKeys.v03387, maskMove57)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 3), #[1, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (105829) 4194304, #[(⟨4, 15, 0, 2, #[1, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 2, #[1, 1, 0, 0]⟩, -1), (⟨5, 59, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00354, maskMove49), (EN.Certificate.SharedKeys.v01156, maskMove58), (EN.Certificate.SharedKeys.v01494, maskMove51), (EN.Certificate.SharedKeys.v02080, maskMove59), (EN.Certificate.SharedKeys.v02319, maskMove53), (EN.Certificate.SharedKeys.v02580, maskMove60), (EN.Certificate.SharedKeys.v02834, maskMove55), (EN.Certificate.SharedKeys.v03141, maskMove61), (EN.Certificate.SharedKeys.v03387, maskMove57)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 3), #[1, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-1065201) 67108864, #[(⟨4, 15, 0, 2, #[1, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 2, #[1, 0, 1, 0]⟩, -1), (⟨5, 59, 1, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00351, maskMove49), (EN.Certificate.SharedKeys.v01198, maskMove62), (EN.Certificate.SharedKeys.v01572, maskMove52), (EN.Certificate.SharedKeys.v02080, maskMove59), (EN.Certificate.SharedKeys.v02319, maskMove53), (EN.Certificate.SharedKeys.v02656, maskMove63), (EN.Certificate.SharedKeys.v02954, maskMove56), (EN.Certificate.SharedKeys.v03141, maskMove61), (EN.Certificate.SharedKeys.v03387, maskMove57)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 3), #[1, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (261907) 16777216, #[(⟨4, 15, 0, 2, #[1, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 2, #[1, 0, 0, 1]⟩, -1), (⟨5, 185, 0, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00349, maskMove49), (EN.Certificate.SharedKeys.v01874, maskMove64), (EN.Certificate.SharedKeys.v02445, maskMove54), (EN.Certificate.SharedKeys.v02580, maskMove60), (EN.Certificate.SharedKeys.v02834, maskMove55), (EN.Certificate.SharedKeys.v02656, maskMove63), (EN.Certificate.SharedKeys.v02954, maskMove56), (EN.Certificate.SharedKeys.v03141, maskMove61), (EN.Certificate.SharedKeys.v03387, maskMove57)]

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
  replayPatternAt 3 ⟨31, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1432887) 67108864, #[(⟨5, 31, 0, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 31, 0, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 63, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 671, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 127, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 127, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 639, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 671, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 927, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1023, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00920, maskMove50), (EN.Certificate.SharedKeys.v03844, maskMove65), (EN.Certificate.SharedKeys.v04139, maskMove66), (EN.Certificate.SharedKeys.v04162, maskMove67), (EN.Certificate.SharedKeys.v04653, maskMove68), (EN.Certificate.SharedKeys.v04859, maskMove69), (EN.Certificate.SharedKeys.v05699, maskMove70), (EN.Certificate.SharedKeys.v05748, maskMove71), (EN.Certificate.SharedKeys.v06869, maskMove72), (EN.Certificate.SharedKeys.v04871, maskMove73), (EN.Certificate.SharedKeys.v05715, maskMove74), (EN.Certificate.SharedKeys.v05754, maskMove75), (EN.Certificate.SharedKeys.v06877, maskMove76), (EN.Certificate.SharedKeys.v07337, maskMove77), (EN.Certificate.SharedKeys.v07924, maskMove78), (EN.Certificate.SharedKeys.v07956, maskMove79), (EN.Certificate.SharedKeys.v08169, maskMove80)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨31, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-1098083) 33554432, #[(⟨5, 31, 0, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 31, 0, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 663, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 926, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 927, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1023, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00906, maskMove50), (EN.Certificate.SharedKeys.v04800, maskMove81), (EN.Certificate.SharedKeys.v04871, maskMove73), (EN.Certificate.SharedKeys.v05514, maskMove82), (EN.Certificate.SharedKeys.v05715, maskMove74), (EN.Certificate.SharedKeys.v05591, maskMove83), (EN.Certificate.SharedKeys.v05754, maskMove75), (EN.Certificate.SharedKeys.v06677, maskMove84), (EN.Certificate.SharedKeys.v06877, maskMove76), (EN.Certificate.SharedKeys.v07227, maskMove85), (EN.Certificate.SharedKeys.v07337, maskMove77), (EN.Certificate.SharedKeys.v07724, maskMove86), (EN.Certificate.SharedKeys.v07924, maskMove78), (EN.Certificate.SharedKeys.v07756, maskMove87), (EN.Certificate.SharedKeys.v07956, maskMove79), (EN.Certificate.SharedKeys.v08079, maskMove88), (EN.Certificate.SharedKeys.v08169, maskMove80)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex4 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨31, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-800477) 67108864, #[(⟨5, 31, 0, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 31, 0, 2, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 123, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 127, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 635, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 639, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1023, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00915, maskMove50), (EN.Certificate.SharedKeys.v03980, maskMove89), (EN.Certificate.SharedKeys.v04139, maskMove66), (EN.Certificate.SharedKeys.v04572, maskMove90), (EN.Certificate.SharedKeys.v04653, maskMove68), (EN.Certificate.SharedKeys.v05498, maskMove91), (EN.Certificate.SharedKeys.v05699, maskMove70), (EN.Certificate.SharedKeys.v06669, maskMove92), (EN.Certificate.SharedKeys.v06869, maskMove72), (EN.Certificate.SharedKeys.v05514, maskMove82), (EN.Certificate.SharedKeys.v05715, maskMove74), (EN.Certificate.SharedKeys.v06677, maskMove84), (EN.Certificate.SharedKeys.v06877, maskMove76), (EN.Certificate.SharedKeys.v07724, maskMove86), (EN.Certificate.SharedKeys.v07924, maskMove78), (EN.Certificate.SharedKeys.v08079, maskMove88), (EN.Certificate.SharedKeys.v08169, maskMove80)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨31, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-1023303) 67108864, #[(⟨5, 31, 0, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 31, 0, 2, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 123, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 127, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 635, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 639, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1023, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00911, maskMove50), (EN.Certificate.SharedKeys.v04005, maskMove93), (EN.Certificate.SharedKeys.v04162, maskMove67), (EN.Certificate.SharedKeys.v04572, maskMove90), (EN.Certificate.SharedKeys.v04653, maskMove68), (EN.Certificate.SharedKeys.v05547, maskMove94), (EN.Certificate.SharedKeys.v05748, maskMove71), (EN.Certificate.SharedKeys.v06669, maskMove92), (EN.Certificate.SharedKeys.v06869, maskMove72), (EN.Certificate.SharedKeys.v05591, maskMove83), (EN.Certificate.SharedKeys.v05754, maskMove75), (EN.Certificate.SharedKeys.v06677, maskMove84), (EN.Certificate.SharedKeys.v06877, maskMove76), (EN.Certificate.SharedKeys.v07756, maskMove87), (EN.Certificate.SharedKeys.v07956, maskMove79), (EN.Certificate.SharedKeys.v08079, maskMove88), (EN.Certificate.SharedKeys.v08169, maskMove80)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex2 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨31, (0, 1), (0, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-710781) 33554432, #[(⟨5, 31, 0, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 31, 0, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 663, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 671, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 926, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 927, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1023, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00908, maskMove50), (EN.Certificate.SharedKeys.v04758, maskMove95), (EN.Certificate.SharedKeys.v04859, maskMove69), (EN.Certificate.SharedKeys.v05498, maskMove91), (EN.Certificate.SharedKeys.v05699, maskMove70), (EN.Certificate.SharedKeys.v05547, maskMove94), (EN.Certificate.SharedKeys.v05748, maskMove71), (EN.Certificate.SharedKeys.v06669, maskMove92), (EN.Certificate.SharedKeys.v06869, maskMove72), (EN.Certificate.SharedKeys.v07227, maskMove85), (EN.Certificate.SharedKeys.v07337, maskMove77), (EN.Certificate.SharedKeys.v07724, maskMove86), (EN.Certificate.SharedKeys.v07924, maskMove78), (EN.Certificate.SharedKeys.v07756, maskMove87), (EN.Certificate.SharedKeys.v07956, maskMove79), (EN.Certificate.SharedKeys.v08079, maskMove88), (EN.Certificate.SharedKeys.v08169, maskMove80)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨663, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-1898611) 67108864, #[(⟨6, 663, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2359, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39471, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41953, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04801, maskMove0), (EN.Certificate.SharedKeys.v16193, maskMove96), (EN.Certificate.SharedKeys.v16754, maskMove97), (EN.Certificate.SharedKeys.v16794, maskMove98), (EN.Certificate.SharedKeys.v18167, maskMove99), (EN.Certificate.SharedKeys.v16804, maskMove100), (EN.Certificate.SharedKeys.v18180, maskMove101), (EN.Certificate.SharedKeys.v21674, maskMove102), (EN.Certificate.SharedKeys.v22006, maskMove103), (EN.Certificate.SharedKeys.v16818, maskMove2), (EN.Certificate.SharedKeys.v21711, maskMove4), (EN.Certificate.SharedKeys.v18302, maskMove6), (EN.Certificate.SharedKeys.v22275, maskMove8), (EN.Certificate.SharedKeys.v18323, maskMove10), (EN.Certificate.SharedKeys.v22299, maskMove12), (EN.Certificate.SharedKeys.v22407, maskMove14), (EN.Certificate.SharedKeys.v24383, maskMove16), (EN.Certificate.SharedKeys.v24140, maskMove104), (EN.Certificate.SharedKeys.v24203, maskMove36), (EN.Certificate.SharedKeys.v24519, maskMove38), (EN.Certificate.SharedKeys.v24822, maskMove40), (EN.Certificate.SharedKeys.v24531, maskMove42), (EN.Certificate.SharedKeys.v24829, maskMove44), (EN.Certificate.SharedKeys.v25103, maskMove46), (EN.Certificate.SharedKeys.v25349, maskMove48), (EN.Certificate.SharedKeys.v24573, maskMove18), (EN.Certificate.SharedKeys.v25204, maskMove20), (EN.Certificate.SharedKeys.v24944, maskMove22), (EN.Certificate.SharedKeys.v25401, maskMove24), (EN.Certificate.SharedKeys.v24959, maskMove26), (EN.Certificate.SharedKeys.v25417, maskMove28), (EN.Certificate.SharedKeys.v25460, maskMove30), (EN.Certificate.SharedKeys.v25577, maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨663, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-238317) 4194304, #[(⟨6, 663, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04800, maskMove0), (EN.Certificate.SharedKeys.v16410, maskMove105), (EN.Certificate.SharedKeys.v16754, maskMove97), (EN.Certificate.SharedKeys.v18029, maskMove106), (EN.Certificate.SharedKeys.v18167, maskMove99), (EN.Certificate.SharedKeys.v18035, maskMove107), (EN.Certificate.SharedKeys.v18180, maskMove101), (EN.Certificate.SharedKeys.v21936, maskMove108), (EN.Certificate.SharedKeys.v22006, maskMove103), (EN.Certificate.SharedKeys.v21688, maskMove3), (EN.Certificate.SharedKeys.v21711, maskMove4), (EN.Certificate.SharedKeys.v22184, maskMove7), (EN.Certificate.SharedKeys.v22275, maskMove8), (EN.Certificate.SharedKeys.v22199, maskMove11), (EN.Certificate.SharedKeys.v22299, maskMove12), (EN.Certificate.SharedKeys.v24335, maskMove15), (EN.Certificate.SharedKeys.v24383, maskMove16), (EN.Certificate.SharedKeys.v22099, maskMove35), (EN.Certificate.SharedKeys.v24203, maskMove36), (EN.Certificate.SharedKeys.v24767, maskMove39), (EN.Certificate.SharedKeys.v24822, maskMove40), (EN.Certificate.SharedKeys.v24774, maskMove43), (EN.Certificate.SharedKeys.v24829, maskMove44), (EN.Certificate.SharedKeys.v25320, maskMove47), (EN.Certificate.SharedKeys.v25349, maskMove48), (EN.Certificate.SharedKeys.v25158, maskMove19), (EN.Certificate.SharedKeys.v25204, maskMove20), (EN.Certificate.SharedKeys.v25365, maskMove23), (EN.Certificate.SharedKeys.v25401, maskMove24), (EN.Certificate.SharedKeys.v25381, maskMove27), (EN.Certificate.SharedKeys.v25417, maskMove28), (EN.Certificate.SharedKeys.v25519, maskMove31), (EN.Certificate.SharedKeys.v25577, maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex1 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨663, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (417185) 16777216, #[(⟨6, 663, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2859, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39471, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04799, maskMove0), (EN.Certificate.SharedKeys.v16697, maskMove109), (EN.Certificate.SharedKeys.v16794, maskMove98), (EN.Certificate.SharedKeys.v18029, maskMove106), (EN.Certificate.SharedKeys.v18167, maskMove99), (EN.Certificate.SharedKeys.v21651, maskMove110), (EN.Certificate.SharedKeys.v21674, maskMove102), (EN.Certificate.SharedKeys.v21936, maskMove108), (EN.Certificate.SharedKeys.v22006, maskMove103), (EN.Certificate.SharedKeys.v18219, maskMove5), (EN.Certificate.SharedKeys.v18302, maskMove6), (EN.Certificate.SharedKeys.v22184, maskMove7), (EN.Certificate.SharedKeys.v22275, maskMove8), (EN.Certificate.SharedKeys.v22329, maskMove13), (EN.Certificate.SharedKeys.v22407, maskMove14), (EN.Certificate.SharedKeys.v24335, maskMove15), (EN.Certificate.SharedKeys.v24383, maskMove16), (EN.Certificate.SharedKeys.v24482, maskMove37), (EN.Certificate.SharedKeys.v24519, maskMove38), (EN.Certificate.SharedKeys.v24767, maskMove39), (EN.Certificate.SharedKeys.v24822, maskMove40), (EN.Certificate.SharedKeys.v25064, maskMove45), (EN.Certificate.SharedKeys.v25103, maskMove46), (EN.Certificate.SharedKeys.v25320, maskMove47), (EN.Certificate.SharedKeys.v25349, maskMove48), (EN.Certificate.SharedKeys.v24889, maskMove21), (EN.Certificate.SharedKeys.v24944, maskMove22), (EN.Certificate.SharedKeys.v25365, maskMove23), (EN.Certificate.SharedKeys.v25401, maskMove24), (EN.Certificate.SharedKeys.v25431, maskMove29), (EN.Certificate.SharedKeys.v25460, maskMove30), (EN.Certificate.SharedKeys.v25519, maskMove31), (EN.Certificate.SharedKeys.v25577, maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex2 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨663, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-766677) 33554432, #[(⟨6, 663, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2859, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39471, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04798, maskMove0), (EN.Certificate.SharedKeys.v16708, maskMove111), (EN.Certificate.SharedKeys.v16804, maskMove100), (EN.Certificate.SharedKeys.v18035, maskMove107), (EN.Certificate.SharedKeys.v18180, maskMove101), (EN.Certificate.SharedKeys.v21651, maskMove110), (EN.Certificate.SharedKeys.v21674, maskMove102), (EN.Certificate.SharedKeys.v21936, maskMove108), (EN.Certificate.SharedKeys.v22006, maskMove103), (EN.Certificate.SharedKeys.v18232, maskMove9), (EN.Certificate.SharedKeys.v18323, maskMove10), (EN.Certificate.SharedKeys.v22199, maskMove11), (EN.Certificate.SharedKeys.v22299, maskMove12), (EN.Certificate.SharedKeys.v22329, maskMove13), (EN.Certificate.SharedKeys.v22407, maskMove14), (EN.Certificate.SharedKeys.v24335, maskMove15), (EN.Certificate.SharedKeys.v24383, maskMove16), (EN.Certificate.SharedKeys.v24496, maskMove41), (EN.Certificate.SharedKeys.v24531, maskMove42), (EN.Certificate.SharedKeys.v24774, maskMove43), (EN.Certificate.SharedKeys.v24829, maskMove44), (EN.Certificate.SharedKeys.v25064, maskMove45), (EN.Certificate.SharedKeys.v25103, maskMove46), (EN.Certificate.SharedKeys.v25320, maskMove47), (EN.Certificate.SharedKeys.v25349, maskMove48), (EN.Certificate.SharedKeys.v24904, maskMove25), (EN.Certificate.SharedKeys.v24959, maskMove26), (EN.Certificate.SharedKeys.v25381, maskMove27), (EN.Certificate.SharedKeys.v25417, maskMove28), (EN.Certificate.SharedKeys.v25431, maskMove29), (EN.Certificate.SharedKeys.v25460, maskMove30), (EN.Certificate.SharedKeys.v25519, maskMove31), (EN.Certificate.SharedKeys.v25577, maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex3 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨663, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-2774107) 33554432, #[(⟨6, 663, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2862, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04797, maskMove0), (EN.Certificate.SharedKeys.v16725, maskMove1), (EN.Certificate.SharedKeys.v16818, maskMove2), (EN.Certificate.SharedKeys.v21688, maskMove3), (EN.Certificate.SharedKeys.v21711, maskMove4), (EN.Certificate.SharedKeys.v18219, maskMove5), (EN.Certificate.SharedKeys.v18302, maskMove6), (EN.Certificate.SharedKeys.v22184, maskMove7), (EN.Certificate.SharedKeys.v22275, maskMove8), (EN.Certificate.SharedKeys.v18232, maskMove9), (EN.Certificate.SharedKeys.v18323, maskMove10), (EN.Certificate.SharedKeys.v22199, maskMove11), (EN.Certificate.SharedKeys.v22299, maskMove12), (EN.Certificate.SharedKeys.v22329, maskMove13), (EN.Certificate.SharedKeys.v22407, maskMove14), (EN.Certificate.SharedKeys.v24335, maskMove15), (EN.Certificate.SharedKeys.v24383, maskMove16), (EN.Certificate.SharedKeys.v24545, maskMove17), (EN.Certificate.SharedKeys.v24573, maskMove18), (EN.Certificate.SharedKeys.v25158, maskMove19), (EN.Certificate.SharedKeys.v25204, maskMove20), (EN.Certificate.SharedKeys.v24889, maskMove21), (EN.Certificate.SharedKeys.v24944, maskMove22), (EN.Certificate.SharedKeys.v25365, maskMove23), (EN.Certificate.SharedKeys.v25401, maskMove24), (EN.Certificate.SharedKeys.v24904, maskMove25), (EN.Certificate.SharedKeys.v24959, maskMove26), (EN.Certificate.SharedKeys.v25381, maskMove27), (EN.Certificate.SharedKeys.v25417, maskMove28), (EN.Certificate.SharedKeys.v25431, maskMove29), (EN.Certificate.SharedKeys.v25460, maskMove30), (EN.Certificate.SharedKeys.v25519, maskMove31), (EN.Certificate.SharedKeys.v25577, maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04160
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04176

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 4
  source := 663
  destination := 663
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 5
  source := 1050903
  destination := 39522
  witness := ⟨#[2, 1, 3, 4, 5, 0, 6], #[5, 1, 0, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 1050935
  destination := 41953
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 1051927
  destination := 39538
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 1051959
  destination := 41955
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 1067287
  destination := 42101
  witness := ⟨#[0, 3, 1, 6, 4, 5, 2], #[0, 2, 6, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 1067319
  destination := 42103
  witness := ⟨#[0, 3, 1, 6, 4, 5, 2], #[0, 2, 6, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 1068311
  destination := 42222
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 1068343
  destination := 42223
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 1181975
  destination := 42101
  witness := ⟨#[0, 3, 6, 1, 4, 5, 2], #[0, 3, 6, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 1182007
  destination := 42103
  witness := ⟨#[0, 3, 6, 1, 4, 5, 2], #[0, 3, 6, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 1182999
  destination := 42222
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 1183031
  destination := 42223
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 1198359
  destination := 42414
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 1198391
  destination := 42415
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 1199383
  destination := 42478
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 1199415
  destination := 42479
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1575191
  destination := 42108
  witness := ⟨#[0, 6, 3, 4, 1, 5, 2], #[0, 4, 6, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1575223
  destination := 42109
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1576215
  destination := 42422
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1576247
  destination := 42423
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1591575
  destination := 42234
  witness := ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1591607
  destination := 42235
  witness := ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1592599
  destination := 42486
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1592631
  destination := 42487
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1706263
  destination := 42234
  witness := ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1706295
  destination := 42235
  witness := ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1707287
  destination := 42486
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1707319
  destination := 42487
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1722647
  destination := 42492
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1722679
  destination := 42493
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1723671
  destination := 42494
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1723703
  destination := 42495
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 3
  source := 185
  destination := 185
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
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
  source := 889
  destination := 761
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 4
  source := 2921
  destination := 923
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 4
  source := 2937
  destination := 1781
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 4
  source := 9065
  destination := 923
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 4
  source := 9081
  destination := 1781
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 4
  source := 11113
  destination := 5873
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 4
  source := 11129
  destination := 5875
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 4
  source := 17257
  destination := 926
  witness := ⟨#[4, 0, 2, 3, 1, 5], #[1, 4, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 4
  source := 17273
  destination := 5911
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 4
  source := 19305
  destination := 1885
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 4
  source := 19321
  destination := 5943
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 4
  source := 25449
  destination := 1885
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 4
  source := 25465
  destination := 5943
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 4
  source := 27497
  destination := 5950
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 4
  source := 27513
  destination := 5951
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 4
  source := 633
  destination := 633
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 4
  source := 2681
  destination := 762
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 4
  source := 8825
  destination := 762
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 4
  source := 10873
  destination := 1788
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 4
  source := 17017
  destination := 5907
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 19065
  destination := 5941
  witness := ⟨#[2, 1, 0, 5, 4, 3], #[2, 1, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 4
  source := 25209
  destination := 5941
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 4
  source := 27257
  destination := 5949
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 2665
  destination := 694
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 10857
  destination := 1780
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 19049
  destination := 1881
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 27241
  destination := 5948
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 8809
  destination := 694
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 25193
  destination := 1881
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 17001
  destination := 760
  witness := ⟨#[4, 1, 2, 3, 0, 5], #[4, 1, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 2359
  destination := 2359
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 3383
  destination := 2863
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 18743
  destination := 2875
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 19767
  destination := 6831
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 133431
  destination := 2875
  witness := ⟨#[0, 2, 4, 1, 3, 6, 5], #[0, 3, 1, 4, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 134455
  destination := 6831
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 149815
  destination := 39471
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 150839
  destination := 39535
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 526647
  destination := 2878
  witness := ⟨#[0, 4, 2, 3, 1, 6, 5], #[0, 4, 2, 3, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 527671
  destination := 39479
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 543031
  destination := 6845
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 544055
  destination := 39543
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 657719
  destination := 6845
  witness := ⟨#[0, 4, 5, 1, 2, 6, 3], #[0, 3, 4, 6, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 658743
  destination := 39543
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 674103
  destination := 39550
  witness := ⟨#[0, 5, 3, 4, 1, 6, 2], #[0, 4, 6, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 675127
  destination := 41967
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 1050935
  destination := 41953
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 1182007
  destination := 42103
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 3351
  destination := 2545
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 19735
  destination := 6827
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 134423
  destination := 6827
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 150807
  destination := 39533
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 527639
  destination := 39475
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 544023
  destination := 39541
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 658711
  destination := 39541
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 675095
  destination := 41966
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 18711
  destination := 2859
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 149783
  destination := 39463
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 542999
  destination := 6841
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 674071
  destination := 39548
  witness := ⟨#[0, 5, 3, 4, 1, 6, 2], #[0, 4, 6, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 133399
  destination := 2859
  witness := ⟨#[0, 2, 4, 1, 3, 6, 5], #[0, 3, 1, 4, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 657687
  destination := 6841
  witness := ⟨#[0, 4, 5, 1, 2, 6, 3], #[0, 3, 4, 6, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 526615
  destination := 2862
  witness := ⟨#[0, 4, 2, 3, 1, 6, 5], #[0, 4, 2, 3, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 1050903
  destination := 39522
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 1
  source := 7
  destination := 7
  witness := ⟨#[0, 1, 2], #[0, 1, 2]⟩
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
  source := 59
  destination := 31
  witness := ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 2
  source := 27
  destination := 15
  witness := ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 3
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 3
  source := 95
  destination := 63
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 3
  source := 287
  destination := 63
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 3
  source := 351
  destination := 191
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 3
  source := 543
  destination := 207
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 3
  source := 607
  destination := 223
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 3
  source := 799
  destination := 223
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 3
  source := 863
  destination := 255
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨663, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-3299049) 33554432, #[(⟨6, 663, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39522, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41953, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04796, maskMove0), (EN.Certificate.SharedKeys.v21756, maskMove1), (EN.Certificate.SharedKeys.v24140, maskMove2), (EN.Certificate.SharedKeys.v22099, maskMove3), (EN.Certificate.SharedKeys.v24203, maskMove4), (EN.Certificate.SharedKeys.v24482, maskMove5), (EN.Certificate.SharedKeys.v24519, maskMove6), (EN.Certificate.SharedKeys.v24767, maskMove7), (EN.Certificate.SharedKeys.v24822, maskMove8), (EN.Certificate.SharedKeys.v24496, maskMove9), (EN.Certificate.SharedKeys.v24531, maskMove10), (EN.Certificate.SharedKeys.v24774, maskMove11), (EN.Certificate.SharedKeys.v24829, maskMove12), (EN.Certificate.SharedKeys.v25064, maskMove13), (EN.Certificate.SharedKeys.v25103, maskMove14), (EN.Certificate.SharedKeys.v25320, maskMove15), (EN.Certificate.SharedKeys.v25349, maskMove16), (EN.Certificate.SharedKeys.v24545, maskMove17), (EN.Certificate.SharedKeys.v24573, maskMove18), (EN.Certificate.SharedKeys.v25158, maskMove19), (EN.Certificate.SharedKeys.v25204, maskMove20), (EN.Certificate.SharedKeys.v24889, maskMove21), (EN.Certificate.SharedKeys.v24944, maskMove22), (EN.Certificate.SharedKeys.v25365, maskMove23), (EN.Certificate.SharedKeys.v25401, maskMove24), (EN.Certificate.SharedKeys.v24904, maskMove25), (EN.Certificate.SharedKeys.v24959, maskMove26), (EN.Certificate.SharedKeys.v25381, maskMove27), (EN.Certificate.SharedKeys.v25417, maskMove28), (EN.Certificate.SharedKeys.v25431, maskMove29), (EN.Certificate.SharedKeys.v25460, maskMove30), (EN.Certificate.SharedKeys.v25519, maskMove31), (EN.Certificate.SharedKeys.v25577, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex5 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 4), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-1636475) 33554432, #[(⟨5, 185, 3, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 185, 3, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 663, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01931, maskMove33), (EN.Certificate.SharedKeys.v04808, maskMove34), (EN.Certificate.SharedKeys.v06148, maskMove35), (EN.Certificate.SharedKeys.v07128, maskMove36), (EN.Certificate.SharedKeys.v08773, maskMove37), (EN.Certificate.SharedKeys.v07188, maskMove38), (EN.Certificate.SharedKeys.v08787, maskMove39), (EN.Certificate.SharedKeys.v11974, maskMove40), (EN.Certificate.SharedKeys.v12077, maskMove41), (EN.Certificate.SharedKeys.v07239, maskMove42), (EN.Certificate.SharedKeys.v12371, maskMove43), (EN.Certificate.SharedKeys.v09854, maskMove44), (EN.Certificate.SharedKeys.v12645, maskMove45), (EN.Certificate.SharedKeys.v09980, maskMove46), (EN.Certificate.SharedKeys.v12734, maskMove47), (EN.Certificate.SharedKeys.v13088, maskMove48), (EN.Certificate.SharedKeys.v13354, maskMove49)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 4), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-6235713) 67108864, #[(⟨5, 185, 3, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 185, 3, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 633, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 8, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01936, maskMove33), (EN.Certificate.SharedKeys.v04530, maskMove50), (EN.Certificate.SharedKeys.v06148, maskMove35), (EN.Certificate.SharedKeys.v06309, maskMove51), (EN.Certificate.SharedKeys.v08773, maskMove37), (EN.Certificate.SharedKeys.v06330, maskMove52), (EN.Certificate.SharedKeys.v08787, maskMove39), (EN.Certificate.SharedKeys.v09138, maskMove53), (EN.Certificate.SharedKeys.v12077, maskMove41), (EN.Certificate.SharedKeys.v12312, maskMove54), (EN.Certificate.SharedKeys.v12371, maskMove43), (EN.Certificate.SharedKeys.v12543, maskMove55), (EN.Certificate.SharedKeys.v12645, maskMove45), (EN.Certificate.SharedKeys.v12584, maskMove56), (EN.Certificate.SharedKeys.v12734, maskMove47), (EN.Certificate.SharedKeys.v12995, maskMove57), (EN.Certificate.SharedKeys.v13354, maskMove49)]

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
  replayPatternAt 3 ⟨185, (0, 4), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-836999) 8388608, #[(⟨5, 185, 3, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 185, 3, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 694, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5873, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 8, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01930, maskMove33), (EN.Certificate.SharedKeys.v05098, maskMove58), (EN.Certificate.SharedKeys.v06309, maskMove51), (EN.Certificate.SharedKeys.v07128, maskMove36), (EN.Certificate.SharedKeys.v08773, maskMove37), (EN.Certificate.SharedKeys.v08585, maskMove59), (EN.Certificate.SharedKeys.v09138, maskMove53), (EN.Certificate.SharedKeys.v11974, maskMove40), (EN.Certificate.SharedKeys.v12077, maskMove41), (EN.Certificate.SharedKeys.v09532, maskMove60), (EN.Certificate.SharedKeys.v12543, maskMove55), (EN.Certificate.SharedKeys.v09854, maskMove44), (EN.Certificate.SharedKeys.v12645, maskMove45), (EN.Certificate.SharedKeys.v12779, maskMove61), (EN.Certificate.SharedKeys.v12995, maskMove57), (EN.Certificate.SharedKeys.v13088, maskMove48), (EN.Certificate.SharedKeys.v13354, maskMove49)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 4), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-1053853) 33554432, #[(⟨5, 185, 3, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 185, 3, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 694, 7, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5873, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 8, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01929, maskMove33), (EN.Certificate.SharedKeys.v05203, maskMove62), (EN.Certificate.SharedKeys.v06330, maskMove52), (EN.Certificate.SharedKeys.v07188, maskMove38), (EN.Certificate.SharedKeys.v08787, maskMove39), (EN.Certificate.SharedKeys.v08585, maskMove59), (EN.Certificate.SharedKeys.v09138, maskMove53), (EN.Certificate.SharedKeys.v11974, maskMove40), (EN.Certificate.SharedKeys.v12077, maskMove41), (EN.Certificate.SharedKeys.v09599, maskMove63), (EN.Certificate.SharedKeys.v12584, maskMove56), (EN.Certificate.SharedKeys.v09980, maskMove46), (EN.Certificate.SharedKeys.v12734, maskMove47), (EN.Certificate.SharedKeys.v12779, maskMove61), (EN.Certificate.SharedKeys.v12995, maskMove57), (EN.Certificate.SharedKeys.v13088, maskMove48), (EN.Certificate.SharedKeys.v13354, maskMove49)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 4), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-1450599) 33554432, #[(⟨5, 185, 3, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 185, 3, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 760, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 8, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01928, maskMove33), (EN.Certificate.SharedKeys.v05985, maskMove64), (EN.Certificate.SharedKeys.v12312, maskMove54), (EN.Certificate.SharedKeys.v07239, maskMove42), (EN.Certificate.SharedKeys.v12371, maskMove43), (EN.Certificate.SharedKeys.v09532, maskMove60), (EN.Certificate.SharedKeys.v12543, maskMove55), (EN.Certificate.SharedKeys.v09854, maskMove44), (EN.Certificate.SharedKeys.v12645, maskMove45), (EN.Certificate.SharedKeys.v09599, maskMove63), (EN.Certificate.SharedKeys.v12584, maskMove56), (EN.Certificate.SharedKeys.v09980, maskMove46), (EN.Certificate.SharedKeys.v12734, maskMove47), (EN.Certificate.SharedKeys.v12779, maskMove61), (EN.Certificate.SharedKeys.v12995, maskMove57), (EN.Certificate.SharedKeys.v13088, maskMove48), (EN.Certificate.SharedKeys.v13354, maskMove49)]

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
  replayPatternAt 4 ⟨663, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-2056885) 67108864, #[(⟨6, 663, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2359, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39471, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41953, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04808, maskMove0), (EN.Certificate.SharedKeys.v16194, maskMove65), (EN.Certificate.SharedKeys.v16756, maskMove66), (EN.Certificate.SharedKeys.v16796, maskMove67), (EN.Certificate.SharedKeys.v18169, maskMove68), (EN.Certificate.SharedKeys.v16807, maskMove69), (EN.Certificate.SharedKeys.v18182, maskMove70), (EN.Certificate.SharedKeys.v21675, maskMove71), (EN.Certificate.SharedKeys.v22008, maskMove72), (EN.Certificate.SharedKeys.v16819, maskMove73), (EN.Certificate.SharedKeys.v21714, maskMove74), (EN.Certificate.SharedKeys.v18306, maskMove75), (EN.Certificate.SharedKeys.v22280, maskMove76), (EN.Certificate.SharedKeys.v18327, maskMove77), (EN.Certificate.SharedKeys.v22304, maskMove78), (EN.Certificate.SharedKeys.v22409, maskMove79), (EN.Certificate.SharedKeys.v24388, maskMove80), (EN.Certificate.SharedKeys.v24137, maskMove81), (EN.Certificate.SharedKeys.v24192, maskMove4), (EN.Certificate.SharedKeys.v24524, maskMove6), (EN.Certificate.SharedKeys.v24826, maskMove8), (EN.Certificate.SharedKeys.v24535, maskMove82), (EN.Certificate.SharedKeys.v24833, maskMove12), (EN.Certificate.SharedKeys.v25107, maskMove14), (EN.Certificate.SharedKeys.v25353, maskMove16), (EN.Certificate.SharedKeys.v24576, maskMove18), (EN.Certificate.SharedKeys.v25209, maskMove20), (EN.Certificate.SharedKeys.v24949, maskMove22), (EN.Certificate.SharedKeys.v25407, maskMove24), (EN.Certificate.SharedKeys.v24964, maskMove26), (EN.Certificate.SharedKeys.v25421, maskMove28), (EN.Certificate.SharedKeys.v25465, maskMove30), (EN.Certificate.SharedKeys.v25578, maskMove32)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨663, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (480925) 33554432, #[(⟨6, 663, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04807, maskMove0), (EN.Certificate.SharedKeys.v16405, maskMove83), (EN.Certificate.SharedKeys.v16756, maskMove66), (EN.Certificate.SharedKeys.v18031, maskMove84), (EN.Certificate.SharedKeys.v18169, maskMove68), (EN.Certificate.SharedKeys.v18037, maskMove85), (EN.Certificate.SharedKeys.v18182, maskMove70), (EN.Certificate.SharedKeys.v21938, maskMove86), (EN.Certificate.SharedKeys.v22008, maskMove72), (EN.Certificate.SharedKeys.v21690, maskMove87), (EN.Certificate.SharedKeys.v21714, maskMove74), (EN.Certificate.SharedKeys.v22189, maskMove88), (EN.Certificate.SharedKeys.v22280, maskMove76), (EN.Certificate.SharedKeys.v22204, maskMove89), (EN.Certificate.SharedKeys.v22304, maskMove78), (EN.Certificate.SharedKeys.v24340, maskMove90), (EN.Certificate.SharedKeys.v24388, maskMove80), (EN.Certificate.SharedKeys.v22095, maskMove3), (EN.Certificate.SharedKeys.v24192, maskMove4), (EN.Certificate.SharedKeys.v24771, maskMove7), (EN.Certificate.SharedKeys.v24826, maskMove8), (EN.Certificate.SharedKeys.v24778, maskMove11), (EN.Certificate.SharedKeys.v24833, maskMove12), (EN.Certificate.SharedKeys.v25324, maskMove15), (EN.Certificate.SharedKeys.v25353, maskMove16), (EN.Certificate.SharedKeys.v25163, maskMove19), (EN.Certificate.SharedKeys.v25209, maskMove20), (EN.Certificate.SharedKeys.v25371, maskMove23), (EN.Certificate.SharedKeys.v25407, maskMove24), (EN.Certificate.SharedKeys.v25385, maskMove27), (EN.Certificate.SharedKeys.v25421, maskMove28), (EN.Certificate.SharedKeys.v25520, maskMove31), (EN.Certificate.SharedKeys.v25578, maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨663, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (864275) 67108864, #[(⟨6, 663, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2859, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39471, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04806, maskMove0), (EN.Certificate.SharedKeys.v16700, maskMove91), (EN.Certificate.SharedKeys.v16796, maskMove67), (EN.Certificate.SharedKeys.v18031, maskMove84), (EN.Certificate.SharedKeys.v18169, maskMove68), (EN.Certificate.SharedKeys.v21652, maskMove92), (EN.Certificate.SharedKeys.v21675, maskMove71), (EN.Certificate.SharedKeys.v21938, maskMove86), (EN.Certificate.SharedKeys.v22008, maskMove72), (EN.Certificate.SharedKeys.v18223, maskMove93), (EN.Certificate.SharedKeys.v18306, maskMove75), (EN.Certificate.SharedKeys.v22189, maskMove88), (EN.Certificate.SharedKeys.v22280, maskMove76), (EN.Certificate.SharedKeys.v22331, maskMove94), (EN.Certificate.SharedKeys.v22409, maskMove79), (EN.Certificate.SharedKeys.v24340, maskMove90), (EN.Certificate.SharedKeys.v24388, maskMove80), (EN.Certificate.SharedKeys.v24487, maskMove5), (EN.Certificate.SharedKeys.v24524, maskMove6), (EN.Certificate.SharedKeys.v24771, maskMove7), (EN.Certificate.SharedKeys.v24826, maskMove8), (EN.Certificate.SharedKeys.v25068, maskMove13), (EN.Certificate.SharedKeys.v25107, maskMove14), (EN.Certificate.SharedKeys.v25324, maskMove15), (EN.Certificate.SharedKeys.v25353, maskMove16), (EN.Certificate.SharedKeys.v24894, maskMove21), (EN.Certificate.SharedKeys.v24949, maskMove22), (EN.Certificate.SharedKeys.v25371, maskMove23), (EN.Certificate.SharedKeys.v25407, maskMove24), (EN.Certificate.SharedKeys.v25436, maskMove29), (EN.Certificate.SharedKeys.v25465, maskMove30), (EN.Certificate.SharedKeys.v25520, maskMove31), (EN.Certificate.SharedKeys.v25578, maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex2 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨663, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-3741545) 67108864, #[(⟨6, 663, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2859, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39471, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04805, maskMove0), (EN.Certificate.SharedKeys.v16711, maskMove95), (EN.Certificate.SharedKeys.v16807, maskMove69), (EN.Certificate.SharedKeys.v18037, maskMove85), (EN.Certificate.SharedKeys.v18182, maskMove70), (EN.Certificate.SharedKeys.v21652, maskMove92), (EN.Certificate.SharedKeys.v21675, maskMove71), (EN.Certificate.SharedKeys.v21938, maskMove86), (EN.Certificate.SharedKeys.v22008, maskMove72), (EN.Certificate.SharedKeys.v18236, maskMove96), (EN.Certificate.SharedKeys.v18327, maskMove77), (EN.Certificate.SharedKeys.v22204, maskMove89), (EN.Certificate.SharedKeys.v22304, maskMove78), (EN.Certificate.SharedKeys.v22331, maskMove94), (EN.Certificate.SharedKeys.v22409, maskMove79), (EN.Certificate.SharedKeys.v24340, maskMove90), (EN.Certificate.SharedKeys.v24388, maskMove80), (EN.Certificate.SharedKeys.v24505, maskMove9), (EN.Certificate.SharedKeys.v24535, maskMove82), (EN.Certificate.SharedKeys.v24778, maskMove11), (EN.Certificate.SharedKeys.v24833, maskMove12), (EN.Certificate.SharedKeys.v25068, maskMove13), (EN.Certificate.SharedKeys.v25107, maskMove14), (EN.Certificate.SharedKeys.v25324, maskMove15), (EN.Certificate.SharedKeys.v25353, maskMove16), (EN.Certificate.SharedKeys.v24909, maskMove25), (EN.Certificate.SharedKeys.v24964, maskMove26), (EN.Certificate.SharedKeys.v25385, maskMove27), (EN.Certificate.SharedKeys.v25421, maskMove28), (EN.Certificate.SharedKeys.v25436, maskMove29), (EN.Certificate.SharedKeys.v25465, maskMove30), (EN.Certificate.SharedKeys.v25520, maskMove31), (EN.Certificate.SharedKeys.v25578, maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex3 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨663, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (1556171) 33554432, #[(⟨6, 663, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2862, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04804, maskMove0), (EN.Certificate.SharedKeys.v16726, maskMove97), (EN.Certificate.SharedKeys.v16819, maskMove73), (EN.Certificate.SharedKeys.v21690, maskMove87), (EN.Certificate.SharedKeys.v21714, maskMove74), (EN.Certificate.SharedKeys.v18223, maskMove93), (EN.Certificate.SharedKeys.v18306, maskMove75), (EN.Certificate.SharedKeys.v22189, maskMove88), (EN.Certificate.SharedKeys.v22280, maskMove76), (EN.Certificate.SharedKeys.v18236, maskMove96), (EN.Certificate.SharedKeys.v18327, maskMove77), (EN.Certificate.SharedKeys.v22204, maskMove89), (EN.Certificate.SharedKeys.v22304, maskMove78), (EN.Certificate.SharedKeys.v22331, maskMove94), (EN.Certificate.SharedKeys.v22409, maskMove79), (EN.Certificate.SharedKeys.v24340, maskMove90), (EN.Certificate.SharedKeys.v24388, maskMove80), (EN.Certificate.SharedKeys.v24547, maskMove17), (EN.Certificate.SharedKeys.v24576, maskMove18), (EN.Certificate.SharedKeys.v25163, maskMove19), (EN.Certificate.SharedKeys.v25209, maskMove20), (EN.Certificate.SharedKeys.v24894, maskMove21), (EN.Certificate.SharedKeys.v24949, maskMove22), (EN.Certificate.SharedKeys.v25371, maskMove23), (EN.Certificate.SharedKeys.v25407, maskMove24), (EN.Certificate.SharedKeys.v24909, maskMove25), (EN.Certificate.SharedKeys.v24964, maskMove26), (EN.Certificate.SharedKeys.v25385, maskMove27), (EN.Certificate.SharedKeys.v25421, maskMove28), (EN.Certificate.SharedKeys.v25436, maskMove29), (EN.Certificate.SharedKeys.v25465, maskMove30), (EN.Certificate.SharedKeys.v25520, maskMove31), (EN.Certificate.SharedKeys.v25578, maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex4 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨663, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (564919) 67108864, #[(⟨6, 663, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39522, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41953, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04803, maskMove0), (EN.Certificate.SharedKeys.v21760, maskMove98), (EN.Certificate.SharedKeys.v24137, maskMove81), (EN.Certificate.SharedKeys.v22095, maskMove3), (EN.Certificate.SharedKeys.v24192, maskMove4), (EN.Certificate.SharedKeys.v24487, maskMove5), (EN.Certificate.SharedKeys.v24524, maskMove6), (EN.Certificate.SharedKeys.v24771, maskMove7), (EN.Certificate.SharedKeys.v24826, maskMove8), (EN.Certificate.SharedKeys.v24505, maskMove9), (EN.Certificate.SharedKeys.v24535, maskMove82), (EN.Certificate.SharedKeys.v24778, maskMove11), (EN.Certificate.SharedKeys.v24833, maskMove12), (EN.Certificate.SharedKeys.v25068, maskMove13), (EN.Certificate.SharedKeys.v25107, maskMove14), (EN.Certificate.SharedKeys.v25324, maskMove15), (EN.Certificate.SharedKeys.v25353, maskMove16), (EN.Certificate.SharedKeys.v24547, maskMove17), (EN.Certificate.SharedKeys.v24576, maskMove18), (EN.Certificate.SharedKeys.v25163, maskMove19), (EN.Certificate.SharedKeys.v25209, maskMove20), (EN.Certificate.SharedKeys.v24894, maskMove21), (EN.Certificate.SharedKeys.v24949, maskMove22), (EN.Certificate.SharedKeys.v25371, maskMove23), (EN.Certificate.SharedKeys.v25407, maskMove24), (EN.Certificate.SharedKeys.v24909, maskMove25), (EN.Certificate.SharedKeys.v24964, maskMove26), (EN.Certificate.SharedKeys.v25385, maskMove27), (EN.Certificate.SharedKeys.v25421, maskMove28), (EN.Certificate.SharedKeys.v25436, maskMove29), (EN.Certificate.SharedKeys.v25465, maskMove30), (EN.Certificate.SharedKeys.v25520, maskMove31), (EN.Certificate.SharedKeys.v25578, maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex5 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 2), #[0, 0, 2]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-2140605) 33554432, #[(⟨3, 7, 0, 1, #[0, 0, 2]⟩, 1), (⟨3, 7, 0, 1, #[0, 0, 3]⟩, -1), (⟨4, 15, 0, 3, #[2, 0, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[0, 2, 0, 0]⟩, -1), (⟨4, 31, 1, 3, #[0, 2, 0, 0]⟩, -1), (⟨4, 63, 0, 1, #[0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00094, maskMove99), (EN.Certificate.SharedKeys.v00393, maskMove100), (EN.Certificate.SharedKeys.v00556, maskMove101), (EN.Certificate.SharedKeys.v00650, maskMove102), (EN.Certificate.SharedKeys.v00700, maskMove103)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 2), #[0, 0, 2]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-1228027) 67108864, #[(⟨3, 7, 0, 1, #[0, 0, 2]⟩, 1), (⟨3, 7, 0, 1, #[1, 0, 2]⟩, -1), (⟨4, 15, 0, 1, #[0, 0, 2, 0]⟩, -1), (⟨4, 31, 0, 1, #[0, 2, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[0, 0, 2, 0]⟩, -1), (⟨4, 63, 0, 1, #[0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00102, maskMove99), (EN.Certificate.SharedKeys.v00311, maskMove104), (EN.Certificate.SharedKeys.v00547, maskMove105), (EN.Certificate.SharedKeys.v00556, maskMove101), (EN.Certificate.SharedKeys.v00700, maskMove103)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 2), #[0, 0, 2]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-3522607) 67108864, #[(⟨3, 7, 0, 1, #[0, 0, 2]⟩, 1), (⟨3, 7, 0, 1, #[0, 1, 2]⟩, -1), (⟨4, 15, 0, 3, #[0, 0, 2, 0]⟩, -1), (⟨4, 31, 1, 3, #[0, 2, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[0, 0, 2, 0]⟩, -1), (⟨4, 63, 0, 1, #[0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00097, maskMove99), (EN.Certificate.SharedKeys.v00370, maskMove106), (EN.Certificate.SharedKeys.v00547, maskMove105), (EN.Certificate.SharedKeys.v00650, maskMove102), (EN.Certificate.SharedKeys.v00700, maskMove103)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[1, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-361927) 16777216, #[(⟨4, 15, 0, 3, #[1, 0, 0, 1]⟩, 1), (⟨4, 15, 0, 3, #[2, 0, 0, 1]⟩, -1), (⟨5, 31, 0, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 207, 0, 6, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 0, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 6, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 1, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 2, 7, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 191, 0, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 7, #[1, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00394, maskMove104), (EN.Certificate.SharedKeys.v00937, maskMove107), (EN.Certificate.SharedKeys.v01515, maskMove108), (EN.Certificate.SharedKeys.v01594, maskMove109), (EN.Certificate.SharedKeys.v02340, maskMove110), (EN.Certificate.SharedKeys.v02474, maskMove111), (EN.Certificate.SharedKeys.v02899, maskMove112), (EN.Certificate.SharedKeys.v03016, maskMove113), (EN.Certificate.SharedKeys.v03459, maskMove114)]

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

end EN.Certificate.ReplayDegreeRows.Rows04176
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04192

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
  source := 535
  destination := 185
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 3
  source := 543
  destination := 207
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 3
  source := 599
  destination := 221
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 3
  source := 607
  destination := 223
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 3
  source := 791
  destination := 221
  witness := ⟨#[1, 4, 0, 2, 3], #[2, 0, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 3
  source := 799
  destination := 223
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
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
  source := 87
  destination := 59
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 3
  source := 95
  destination := 63
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 3
  source := 343
  destination := 187
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 3
  source := 351
  destination := 191
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 3
  source := 279
  destination := 59
  witness := ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩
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
  source := 185
  destination := 185
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 873
  destination := 663
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 4
  source := 889
  destination := 761
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 2921
  destination := 923
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 2937
  destination := 1781
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 9065
  destination := 923
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 9081
  destination := 1781
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 11113
  destination := 5873
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 11129
  destination := 5875
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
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
  source := 19305
  destination := 1885
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 19321
  destination := 5943
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 25449
  destination := 1885
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 25465
  destination := 5943
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 27497
  destination := 5950
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 4
  source := 27513
  destination := 5951
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 4
  source := 633
  destination := 633
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 4
  source := 2681
  destination := 762
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 4
  source := 8825
  destination := 762
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 4
  source := 10873
  destination := 1788
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 4
  source := 17017
  destination := 5907
  witness := ⟨#[2, 0, 1, 5, 3, 4], #[1, 2, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 4
  source := 19065
  destination := 5941
  witness := ⟨#[2, 1, 0, 5, 4, 3], #[2, 1, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 4
  source := 25209
  destination := 5941
  witness := ⟨#[2, 1, 5, 0, 4, 3], #[3, 1, 0, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 4
  source := 27257
  destination := 5949
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 4
  source := 2665
  destination := 694
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 4
  source := 10857
  destination := 1780
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 4
  source := 19049
  destination := 1881
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 4
  source := 27241
  destination := 5948
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 4
  source := 8809
  destination := 694
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 4
  source := 25193
  destination := 1881
  witness := ⟨#[3, 1, 5, 0, 2, 4], #[3, 1, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 4
  source := 17001
  destination := 760
  witness := ⟨#[4, 1, 2, 3, 0, 5], #[4, 1, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 3
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 3
  source := 543
  destination := 207
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 4
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 4
  source := 319
  destination := 127
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 4
  source := 2111
  destination := 127
  witness := ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 4
  source := 2367
  destination := 639
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 4
  source := 8255
  destination := 671
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 4
  source := 8511
  destination := 703
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 10303
  destination := 703
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 4
  source := 10559
  destination := 767
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 4
  source := 16447
  destination := 671
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 16703
  destination := 703
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 18495
  destination := 703
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 18751
  destination := 767
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 24639
  destination := 927
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 24895
  destination := 959
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 26687
  destination := 959
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 26943
  destination := 1023
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 16431
  destination := 663
  witness := ⟨#[0, 2, 3, 5, 1, 4], #[0, 4, 1, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 16687
  destination := 701
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 18479
  destination := 701
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 18735
  destination := 766
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 24623
  destination := 926
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 24879
  destination := 958
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 26671
  destination := 958
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 26927
  destination := 1022
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 303
  destination := 123
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 2351
  destination := 635
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 8495
  destination := 701
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 10543
  destination := 766
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 2095
  destination := 123
  witness := ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 10287
  destination := 701
  witness := ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[1, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-213571) 16777216, #[(⟨4, 15, 0, 3, #[1, 0, 0, 1]⟩, 1), (⟨4, 15, 0, 3, #[1, 0, 0, 2]⟩, -1), (⟨5, 185, 4, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 6, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 0, 3, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 3, 6, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 7, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 7, #[1, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00385, maskMove0), (EN.Certificate.SharedKeys.v02010, maskMove1), (EN.Certificate.SharedKeys.v02474, maskMove2), (EN.Certificate.SharedKeys.v02599, maskMove3), (EN.Certificate.SharedKeys.v02899, maskMove4), (EN.Certificate.SharedKeys.v02748, maskMove5), (EN.Certificate.SharedKeys.v03016, maskMove6), (EN.Certificate.SharedKeys.v03213, maskMove7), (EN.Certificate.SharedKeys.v03459, maskMove8)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[1, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-3757) 262144, #[(⟨4, 15, 0, 3, #[1, 0, 0, 1]⟩, 1), (⟨4, 15, 0, 3, #[1, 1, 0, 1]⟩, -1), (⟨5, 59, 0, 1, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 63, 0, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 0, 3, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 0, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 191, 0, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 7, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 7, #[1, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00390, maskMove0), (EN.Certificate.SharedKeys.v01132, maskMove9), (EN.Certificate.SharedKeys.v01515, maskMove10), (EN.Certificate.SharedKeys.v02102, maskMove11), (EN.Certificate.SharedKeys.v02340, maskMove12), (EN.Certificate.SharedKeys.v02599, maskMove3), (EN.Certificate.SharedKeys.v02899, maskMove4), (EN.Certificate.SharedKeys.v03213, maskMove7), (EN.Certificate.SharedKeys.v03459, maskMove8)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[1, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (211911) 67108864, #[(⟨4, 15, 0, 3, #[1, 0, 0, 1]⟩, 1), (⟨4, 15, 0, 3, #[1, 0, 1, 1]⟩, -1), (⟨5, 59, 1, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 63, 1, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 3, 6, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 0, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 191, 0, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 7, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 7, #[1, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00387, maskMove0), (EN.Certificate.SharedKeys.v01213, maskMove13), (EN.Certificate.SharedKeys.v01594, maskMove14), (EN.Certificate.SharedKeys.v02102, maskMove11), (EN.Certificate.SharedKeys.v02340, maskMove12), (EN.Certificate.SharedKeys.v02748, maskMove5), (EN.Certificate.SharedKeys.v03016, maskMove6), (EN.Certificate.SharedKeys.v03213, maskMove7), (EN.Certificate.SharedKeys.v03459, maskMove8)]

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
  replayPatternAt 3 ⟨185, (1, 2), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-268487) 33554432, #[(⟨5, 185, 4, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 185, 4, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 663, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 7, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 6, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02005, maskMove15), (EN.Certificate.SharedKeys.v04815, maskMove16), (EN.Certificate.SharedKeys.v06187, maskMove17), (EN.Certificate.SharedKeys.v07122, maskMove18), (EN.Certificate.SharedKeys.v08836, maskMove19), (EN.Certificate.SharedKeys.v07174, maskMove20), (EN.Certificate.SharedKeys.v08885, maskMove21), (EN.Certificate.SharedKeys.v11999, maskMove22), (EN.Certificate.SharedKeys.v12130, maskMove23), (EN.Certificate.SharedKeys.v07245, maskMove24), (EN.Certificate.SharedKeys.v12358, maskMove25), (EN.Certificate.SharedKeys.v09840, maskMove26), (EN.Certificate.SharedKeys.v12627, maskMove27), (EN.Certificate.SharedKeys.v09966, maskMove28), (EN.Certificate.SharedKeys.v12723, maskMove29), (EN.Certificate.SharedKeys.v13104, maskMove30), (EN.Certificate.SharedKeys.v13380, maskMove31)]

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
  replayPatternAt 3 ⟨185, (1, 2), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-1620955) 33554432, #[(⟨5, 185, 4, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 185, 4, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 633, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 7, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 6, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02010, maskMove15), (EN.Certificate.SharedKeys.v04553, maskMove32), (EN.Certificate.SharedKeys.v06187, maskMove17), (EN.Certificate.SharedKeys.v06344, maskMove33), (EN.Certificate.SharedKeys.v08836, maskMove19), (EN.Certificate.SharedKeys.v06379, maskMove34), (EN.Certificate.SharedKeys.v08885, maskMove21), (EN.Certificate.SharedKeys.v09150, maskMove35), (EN.Certificate.SharedKeys.v12130, maskMove23), (EN.Certificate.SharedKeys.v12308, maskMove36), (EN.Certificate.SharedKeys.v12358, maskMove25), (EN.Certificate.SharedKeys.v12533, maskMove37), (EN.Certificate.SharedKeys.v12627, maskMove27), (EN.Certificate.SharedKeys.v12577, maskMove38), (EN.Certificate.SharedKeys.v12723, maskMove29), (EN.Certificate.SharedKeys.v13021, maskMove39), (EN.Certificate.SharedKeys.v13380, maskMove31)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨185, (1, 2), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-386363) 16777216, #[(⟨5, 185, 4, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 185, 4, 7, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 694, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5873, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 6, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02004, maskMove15), (EN.Certificate.SharedKeys.v05077, maskMove40), (EN.Certificate.SharedKeys.v06344, maskMove33), (EN.Certificate.SharedKeys.v07122, maskMove18), (EN.Certificate.SharedKeys.v08836, maskMove19), (EN.Certificate.SharedKeys.v08605, maskMove41), (EN.Certificate.SharedKeys.v09150, maskMove35), (EN.Certificate.SharedKeys.v11999, maskMove22), (EN.Certificate.SharedKeys.v12130, maskMove23), (EN.Certificate.SharedKeys.v09525, maskMove42), (EN.Certificate.SharedKeys.v12533, maskMove37), (EN.Certificate.SharedKeys.v09840, maskMove26), (EN.Certificate.SharedKeys.v12627, maskMove27), (EN.Certificate.SharedKeys.v12795, maskMove43), (EN.Certificate.SharedKeys.v13021, maskMove39), (EN.Certificate.SharedKeys.v13104, maskMove30), (EN.Certificate.SharedKeys.v13380, maskMove31)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨185, (1, 2), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-690847) 33554432, #[(⟨5, 185, 4, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 185, 4, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 694, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 7, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5873, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 6, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02003, maskMove15), (EN.Certificate.SharedKeys.v05140, maskMove44), (EN.Certificate.SharedKeys.v06379, maskMove34), (EN.Certificate.SharedKeys.v07174, maskMove20), (EN.Certificate.SharedKeys.v08885, maskMove21), (EN.Certificate.SharedKeys.v08605, maskMove41), (EN.Certificate.SharedKeys.v09150, maskMove35), (EN.Certificate.SharedKeys.v11999, maskMove22), (EN.Certificate.SharedKeys.v12130, maskMove23), (EN.Certificate.SharedKeys.v09585, maskMove45), (EN.Certificate.SharedKeys.v12577, maskMove38), (EN.Certificate.SharedKeys.v09966, maskMove28), (EN.Certificate.SharedKeys.v12723, maskMove29), (EN.Certificate.SharedKeys.v12795, maskMove43), (EN.Certificate.SharedKeys.v13021, maskMove39), (EN.Certificate.SharedKeys.v13104, maskMove30), (EN.Certificate.SharedKeys.v13380, maskMove31)]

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
  replayPatternAt 3 ⟨185, (1, 2), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-257305) 67108864, #[(⟨5, 185, 4, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 185, 4, 7, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 760, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02002, maskMove15), (EN.Certificate.SharedKeys.v06049, maskMove46), (EN.Certificate.SharedKeys.v12308, maskMove36), (EN.Certificate.SharedKeys.v07245, maskMove24), (EN.Certificate.SharedKeys.v12358, maskMove25), (EN.Certificate.SharedKeys.v09525, maskMove42), (EN.Certificate.SharedKeys.v12533, maskMove37), (EN.Certificate.SharedKeys.v09840, maskMove26), (EN.Certificate.SharedKeys.v12627, maskMove27), (EN.Certificate.SharedKeys.v09585, maskMove45), (EN.Certificate.SharedKeys.v12577, maskMove38), (EN.Certificate.SharedKeys.v09966, maskMove28), (EN.Certificate.SharedKeys.v12723, maskMove29), (EN.Certificate.SharedKeys.v12795, maskMove43), (EN.Certificate.SharedKeys.v13021, maskMove39), (EN.Certificate.SharedKeys.v13104, maskMove30), (EN.Certificate.SharedKeys.v13380, maskMove31)]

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
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[1, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-2179515) 67108864, #[(⟨4, 15, 0, 3, #[1, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 3, #[2, 0, 0, 0]⟩, -1), (⟨5, 31, 0, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00393, maskMove0), (EN.Certificate.SharedKeys.v00936, maskMove47), (EN.Certificate.SharedKeys.v01514, maskMove10), (EN.Certificate.SharedKeys.v01593, maskMove14), (EN.Certificate.SharedKeys.v02339, maskMove12), (EN.Certificate.SharedKeys.v02472, maskMove48), (EN.Certificate.SharedKeys.v02897, maskMove4), (EN.Certificate.SharedKeys.v03015, maskMove6), (EN.Certificate.SharedKeys.v03458, maskMove8)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[1, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-1648269) 67108864, #[(⟨4, 15, 0, 3, #[1, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 3, #[1, 1, 0, 0]⟩, -1), (⟨5, 59, 0, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 0, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00389, maskMove0), (EN.Certificate.SharedKeys.v01130, maskMove9), (EN.Certificate.SharedKeys.v01514, maskMove10), (EN.Certificate.SharedKeys.v02101, maskMove11), (EN.Certificate.SharedKeys.v02339, maskMove12), (EN.Certificate.SharedKeys.v02596, maskMove3), (EN.Certificate.SharedKeys.v02897, maskMove4), (EN.Certificate.SharedKeys.v03212, maskMove7), (EN.Certificate.SharedKeys.v03458, maskMove8)]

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
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[1, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (858635) 67108864, #[(⟨4, 15, 0, 3, #[1, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 3, #[1, 0, 1, 0]⟩, -1), (⟨5, 59, 1, 4, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 1, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 0, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00386, maskMove0), (EN.Certificate.SharedKeys.v01211, maskMove13), (EN.Certificate.SharedKeys.v01593, maskMove14), (EN.Certificate.SharedKeys.v02101, maskMove11), (EN.Certificate.SharedKeys.v02339, maskMove12), (EN.Certificate.SharedKeys.v02745, maskMove5), (EN.Certificate.SharedKeys.v03015, maskMove6), (EN.Certificate.SharedKeys.v03212, maskMove7), (EN.Certificate.SharedKeys.v03458, maskMove8)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[1, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-5221357) 67108864, #[(⟨4, 15, 0, 3, #[1, 0, 0, 0]⟩, 1), (⟨4, 15, 0, 3, #[1, 0, 0, 1]⟩, -1), (⟨5, 185, 4, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 0, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 6, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 1, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00384, maskMove0), (EN.Certificate.SharedKeys.v02001, maskMove1), (EN.Certificate.SharedKeys.v02472, maskMove48), (EN.Certificate.SharedKeys.v02596, maskMove3), (EN.Certificate.SharedKeys.v02897, maskMove4), (EN.Certificate.SharedKeys.v02745, maskMove5), (EN.Certificate.SharedKeys.v03015, maskMove6), (EN.Certificate.SharedKeys.v03212, maskMove7), (EN.Certificate.SharedKeys.v03458, maskMove8)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨31, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (69943) 33554432, #[(⟨5, 31, 0, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 31, 0, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 63, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 671, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 127, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 127, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 639, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 671, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 927, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1023, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00937, maskMove47), (EN.Certificate.SharedKeys.v03850, maskMove49), (EN.Certificate.SharedKeys.v04145, maskMove50), (EN.Certificate.SharedKeys.v04169, maskMove51), (EN.Certificate.SharedKeys.v04659, maskMove52), (EN.Certificate.SharedKeys.v04875, maskMove53), (EN.Certificate.SharedKeys.v05727, maskMove54), (EN.Certificate.SharedKeys.v05774, maskMove55), (EN.Certificate.SharedKeys.v06904, maskMove56), (EN.Certificate.SharedKeys.v04877, maskMove57), (EN.Certificate.SharedKeys.v05729, maskMove58), (EN.Certificate.SharedKeys.v05775, maskMove59), (EN.Certificate.SharedKeys.v06905, maskMove60), (EN.Certificate.SharedKeys.v07351, maskMove61), (EN.Certificate.SharedKeys.v07944, maskMove62), (EN.Certificate.SharedKeys.v07976, maskMove63), (EN.Certificate.SharedKeys.v08192, maskMove64)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨31, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-27683) 67108864, #[(⟨5, 31, 0, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 31, 0, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 663, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 766, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 926, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 927, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1023, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00927, maskMove47), (EN.Certificate.SharedKeys.v04814, maskMove65), (EN.Certificate.SharedKeys.v04877, maskMove57), (EN.Certificate.SharedKeys.v05528, maskMove66), (EN.Certificate.SharedKeys.v05729, maskMove58), (EN.Certificate.SharedKeys.v05605, maskMove67), (EN.Certificate.SharedKeys.v05775, maskMove59), (EN.Certificate.SharedKeys.v06705, maskMove68), (EN.Certificate.SharedKeys.v06905, maskMove60), (EN.Certificate.SharedKeys.v07241, maskMove69), (EN.Certificate.SharedKeys.v07351, maskMove61), (EN.Certificate.SharedKeys.v07744, maskMove70), (EN.Certificate.SharedKeys.v07944, maskMove62), (EN.Certificate.SharedKeys.v07776, maskMove71), (EN.Certificate.SharedKeys.v07976, maskMove63), (EN.Certificate.SharedKeys.v08102, maskMove72), (EN.Certificate.SharedKeys.v08192, maskMove64)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex4 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨31, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (143965) 67108864, #[(⟨5, 31, 0, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 31, 0, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 123, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 127, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 635, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 639, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1023, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00933, maskMove47), (EN.Certificate.SharedKeys.v03987, maskMove73), (EN.Certificate.SharedKeys.v04145, maskMove50), (EN.Certificate.SharedKeys.v04579, maskMove74), (EN.Certificate.SharedKeys.v04659, maskMove52), (EN.Certificate.SharedKeys.v05526, maskMove75), (EN.Certificate.SharedKeys.v05727, maskMove54), (EN.Certificate.SharedKeys.v06704, maskMove76), (EN.Certificate.SharedKeys.v06904, maskMove56), (EN.Certificate.SharedKeys.v05528, maskMove66), (EN.Certificate.SharedKeys.v05729, maskMove58), (EN.Certificate.SharedKeys.v06705, maskMove68), (EN.Certificate.SharedKeys.v06905, maskMove60), (EN.Certificate.SharedKeys.v07744, maskMove70), (EN.Certificate.SharedKeys.v07944, maskMove62), (EN.Certificate.SharedKeys.v08102, maskMove72), (EN.Certificate.SharedKeys.v08192, maskMove64)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨31, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-113787) 33554432, #[(⟨5, 31, 0, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 31, 0, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 123, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 127, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 635, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 639, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1023, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00930, maskMove47), (EN.Certificate.SharedKeys.v04012, maskMove77), (EN.Certificate.SharedKeys.v04169, maskMove51), (EN.Certificate.SharedKeys.v04579, maskMove74), (EN.Certificate.SharedKeys.v04659, maskMove52), (EN.Certificate.SharedKeys.v05603, maskMove78), (EN.Certificate.SharedKeys.v05774, maskMove55), (EN.Certificate.SharedKeys.v06704, maskMove76), (EN.Certificate.SharedKeys.v06904, maskMove56), (EN.Certificate.SharedKeys.v05605, maskMove67), (EN.Certificate.SharedKeys.v05775, maskMove59), (EN.Certificate.SharedKeys.v06705, maskMove68), (EN.Certificate.SharedKeys.v06905, maskMove60), (EN.Certificate.SharedKeys.v07776, maskMove71), (EN.Certificate.SharedKeys.v07976, maskMove63), (EN.Certificate.SharedKeys.v08102, maskMove72), (EN.Certificate.SharedKeys.v08192, maskMove64)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04192
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04208

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 3
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 4
  source := 8239
  destination := 663
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 8255
  destination := 671
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 4
  source := 8495
  destination := 701
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 4
  source := 8511
  destination := 703
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 4
  source := 10287
  destination := 701
  witness := ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 10303
  destination := 703
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 4
  source := 10543
  destination := 766
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 4
  source := 10559
  destination := 767
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 4
  source := 24623
  destination := 926
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 24639
  destination := 927
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 24879
  destination := 958
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 24895
  destination := 959
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 4
  source := 26671
  destination := 958
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 26687
  destination := 959
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 4
  source := 26927
  destination := 1022
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 26943
  destination := 1023
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 4
  source := 663
  destination := 663
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 2359
  destination := 2359
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 3383
  destination := 2863
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 18743
  destination := 2875
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 19767
  destination := 6831
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 133431
  destination := 2875
  witness := ⟨#[0, 2, 4, 1, 3, 6, 5], #[0, 3, 1, 4, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 134455
  destination := 6831
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 149815
  destination := 39471
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 150839
  destination := 39535
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 526647
  destination := 2878
  witness := ⟨#[0, 4, 2, 3, 1, 6, 5], #[0, 4, 2, 3, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 527671
  destination := 39479
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 543031
  destination := 6845
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 544055
  destination := 39543
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 657719
  destination := 6845
  witness := ⟨#[0, 4, 5, 1, 2, 6, 3], #[0, 3, 4, 6, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 658743
  destination := 39543
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 674103
  destination := 39550
  witness := ⟨#[0, 5, 3, 4, 1, 6, 2], #[0, 4, 6, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 675127
  destination := 41967
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 1050935
  destination := 41953
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 1051959
  destination := 41955
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 1067319
  destination := 42103
  witness := ⟨#[0, 3, 1, 6, 4, 5, 2], #[0, 2, 6, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 1068343
  destination := 42223
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 1182007
  destination := 42103
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 1183031
  destination := 42223
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 1198391
  destination := 42415
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1199415
  destination := 42479
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1575223
  destination := 42109
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1576247
  destination := 42423
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1591607
  destination := 42235
  witness := ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1592631
  destination := 42487
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1706295
  destination := 42235
  witness := ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1707319
  destination := 42487
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1722679
  destination := 42493
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1723703
  destination := 42495
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 3351
  destination := 2545
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 19735
  destination := 6827
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 134423
  destination := 6827
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 150807
  destination := 39533
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 527639
  destination := 39475
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 544023
  destination := 39541
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 658711
  destination := 39541
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 675095
  destination := 41966
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1051927
  destination := 39538
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1068311
  destination := 42222
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1182999
  destination := 42222
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1199383
  destination := 42478
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1576215
  destination := 42422
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1592599
  destination := 42486
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 1707287
  destination := 42486
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 1723671
  destination := 42494
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 18711
  destination := 2859
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 149783
  destination := 39463
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 542999
  destination := 6841
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 674071
  destination := 39548
  witness := ⟨#[0, 5, 3, 4, 1, 6, 2], #[0, 4, 6, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1067287
  destination := 42101
  witness := ⟨#[0, 3, 1, 6, 4, 5, 2], #[0, 2, 6, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1198359
  destination := 42414
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1591575
  destination := 42234
  witness := ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1722647
  destination := 42492
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 133399
  destination := 2859
  witness := ⟨#[0, 2, 4, 1, 3, 6, 5], #[0, 3, 1, 4, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 657687
  destination := 6841
  witness := ⟨#[0, 4, 5, 1, 2, 6, 3], #[0, 3, 4, 6, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1181975
  destination := 42101
  witness := ⟨#[0, 3, 6, 1, 4, 5, 2], #[0, 3, 6, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1706263
  destination := 42234
  witness := ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 526615
  destination := 2862
  witness := ⟨#[0, 4, 2, 3, 1, 6, 5], #[0, 4, 2, 3, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1575191
  destination := 42108
  witness := ⟨#[0, 6, 3, 4, 1, 5, 2], #[0, 4, 6, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1050903
  destination := 39522
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 3
  source := 95
  destination := 63
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 3
  source := 287
  destination := 63
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 3
  source := 351
  destination := 191
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 3
  source := 543
  destination := 207
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 3
  source := 607
  destination := 223
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 3
  source := 799
  destination := 223
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 3
  source := 863
  destination := 255
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 3
  source := 87
  destination := 59
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 3
  source := 343
  destination := 187
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 3
  source := 599
  destination := 221
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 3
  source := 855
  destination := 254
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 3
  source := 535
  destination := 185
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 3
  source := 791
  destination := 221
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 319
  destination := 127
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 2111
  destination := 127
  witness := ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 4
  source := 2367
  destination := 639
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 4
  source := 8255
  destination := 671
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 4
  source := 10303
  destination := 703
  witness := ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 4
  source := 16447
  destination := 671
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 4
  source := 16703
  destination := 703
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 4
  source := 18495
  destination := 703
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 4
  source := 18751
  destination := 767
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 4
  source := 16431
  destination := 663
  witness := ⟨#[0, 2, 3, 5, 1, 4], #[0, 4, 1, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 4
  source := 16687
  destination := 701
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 4
  source := 18479
  destination := 701
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 4
  source := 18735
  destination := 766
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 3
  source := 31
  destination := 31
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 4
  source := 303
  destination := 123
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 4
  source := 2351
  destination := 635
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨31, (0, 1), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-111693) 8388608, #[(⟨5, 31, 0, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 31, 0, 4, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 663, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 671, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 926, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 927, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 2, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1023, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00928, maskMove0), (EN.Certificate.SharedKeys.v04810, maskMove1), (EN.Certificate.SharedKeys.v04875, maskMove2), (EN.Certificate.SharedKeys.v05526, maskMove3), (EN.Certificate.SharedKeys.v05727, maskMove4), (EN.Certificate.SharedKeys.v05603, maskMove5), (EN.Certificate.SharedKeys.v05774, maskMove6), (EN.Certificate.SharedKeys.v06704, maskMove7), (EN.Certificate.SharedKeys.v06904, maskMove8), (EN.Certificate.SharedKeys.v07241, maskMove9), (EN.Certificate.SharedKeys.v07351, maskMove10), (EN.Certificate.SharedKeys.v07744, maskMove11), (EN.Certificate.SharedKeys.v07944, maskMove12), (EN.Certificate.SharedKeys.v07776, maskMove13), (EN.Certificate.SharedKeys.v07976, maskMove14), (EN.Certificate.SharedKeys.v08102, maskMove15), (EN.Certificate.SharedKeys.v08192, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨663, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-461321) 67108864, #[(⟨6, 663, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2359, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39471, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41953, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04815, maskMove17), (EN.Certificate.SharedKeys.v16195, maskMove18), (EN.Certificate.SharedKeys.v16757, maskMove19), (EN.Certificate.SharedKeys.v16795, maskMove20), (EN.Certificate.SharedKeys.v18171, maskMove21), (EN.Certificate.SharedKeys.v16805, maskMove22), (EN.Certificate.SharedKeys.v18184, maskMove23), (EN.Certificate.SharedKeys.v21676, maskMove24), (EN.Certificate.SharedKeys.v22011, maskMove25), (EN.Certificate.SharedKeys.v16820, maskMove26), (EN.Certificate.SharedKeys.v21712, maskMove27), (EN.Certificate.SharedKeys.v18304, maskMove28), (EN.Certificate.SharedKeys.v22277, maskMove29), (EN.Certificate.SharedKeys.v18325, maskMove30), (EN.Certificate.SharedKeys.v22301, maskMove31), (EN.Certificate.SharedKeys.v22412, maskMove32), (EN.Certificate.SharedKeys.v24389, maskMove33), (EN.Certificate.SharedKeys.v24142, maskMove34), (EN.Certificate.SharedKeys.v24205, maskMove35), (EN.Certificate.SharedKeys.v24522, maskMove36), (EN.Certificate.SharedKeys.v24827, maskMove37), (EN.Certificate.SharedKeys.v24534, maskMove38), (EN.Certificate.SharedKeys.v24834, maskMove39), (EN.Certificate.SharedKeys.v25108, maskMove40), (EN.Certificate.SharedKeys.v25354, maskMove41), (EN.Certificate.SharedKeys.v24577, maskMove42), (EN.Certificate.SharedKeys.v25208, maskMove43), (EN.Certificate.SharedKeys.v24948, maskMove44), (EN.Certificate.SharedKeys.v25406, maskMove45), (EN.Certificate.SharedKeys.v24963, maskMove46), (EN.Certificate.SharedKeys.v25420, maskMove47), (EN.Certificate.SharedKeys.v25466, maskMove48), (EN.Certificate.SharedKeys.v25579, maskMove49)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨663, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-1049431) 67108864, #[(⟨6, 663, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04814, maskMove17), (EN.Certificate.SharedKeys.v16411, maskMove50), (EN.Certificate.SharedKeys.v16757, maskMove19), (EN.Certificate.SharedKeys.v18033, maskMove51), (EN.Certificate.SharedKeys.v18171, maskMove21), (EN.Certificate.SharedKeys.v18039, maskMove52), (EN.Certificate.SharedKeys.v18184, maskMove23), (EN.Certificate.SharedKeys.v21941, maskMove53), (EN.Certificate.SharedKeys.v22011, maskMove25), (EN.Certificate.SharedKeys.v21689, maskMove54), (EN.Certificate.SharedKeys.v21712, maskMove27), (EN.Certificate.SharedKeys.v22186, maskMove55), (EN.Certificate.SharedKeys.v22277, maskMove29), (EN.Certificate.SharedKeys.v22201, maskMove56), (EN.Certificate.SharedKeys.v22301, maskMove31), (EN.Certificate.SharedKeys.v24341, maskMove57), (EN.Certificate.SharedKeys.v24389, maskMove33), (EN.Certificate.SharedKeys.v22106, maskMove58), (EN.Certificate.SharedKeys.v24205, maskMove35), (EN.Certificate.SharedKeys.v24772, maskMove59), (EN.Certificate.SharedKeys.v24827, maskMove37), (EN.Certificate.SharedKeys.v24779, maskMove60), (EN.Certificate.SharedKeys.v24834, maskMove39), (EN.Certificate.SharedKeys.v25325, maskMove61), (EN.Certificate.SharedKeys.v25354, maskMove41), (EN.Certificate.SharedKeys.v25162, maskMove62), (EN.Certificate.SharedKeys.v25208, maskMove43), (EN.Certificate.SharedKeys.v25370, maskMove63), (EN.Certificate.SharedKeys.v25406, maskMove45), (EN.Certificate.SharedKeys.v25384, maskMove64), (EN.Certificate.SharedKeys.v25420, maskMove47), (EN.Certificate.SharedKeys.v25521, maskMove65), (EN.Certificate.SharedKeys.v25579, maskMove49)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex1 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨663, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (234257) 33554432, #[(⟨6, 663, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2859, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39471, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04813, maskMove17), (EN.Certificate.SharedKeys.v16698, maskMove66), (EN.Certificate.SharedKeys.v16795, maskMove20), (EN.Certificate.SharedKeys.v18033, maskMove51), (EN.Certificate.SharedKeys.v18171, maskMove21), (EN.Certificate.SharedKeys.v21653, maskMove67), (EN.Certificate.SharedKeys.v21676, maskMove24), (EN.Certificate.SharedKeys.v21941, maskMove53), (EN.Certificate.SharedKeys.v22011, maskMove25), (EN.Certificate.SharedKeys.v18221, maskMove68), (EN.Certificate.SharedKeys.v18304, maskMove28), (EN.Certificate.SharedKeys.v22186, maskMove55), (EN.Certificate.SharedKeys.v22277, maskMove29), (EN.Certificate.SharedKeys.v22334, maskMove69), (EN.Certificate.SharedKeys.v22412, maskMove32), (EN.Certificate.SharedKeys.v24341, maskMove57), (EN.Certificate.SharedKeys.v24389, maskMove33), (EN.Certificate.SharedKeys.v24485, maskMove70), (EN.Certificate.SharedKeys.v24522, maskMove36), (EN.Certificate.SharedKeys.v24772, maskMove59), (EN.Certificate.SharedKeys.v24827, maskMove37), (EN.Certificate.SharedKeys.v25069, maskMove71), (EN.Certificate.SharedKeys.v25108, maskMove40), (EN.Certificate.SharedKeys.v25325, maskMove61), (EN.Certificate.SharedKeys.v25354, maskMove41), (EN.Certificate.SharedKeys.v24893, maskMove72), (EN.Certificate.SharedKeys.v24948, maskMove44), (EN.Certificate.SharedKeys.v25370, maskMove63), (EN.Certificate.SharedKeys.v25406, maskMove45), (EN.Certificate.SharedKeys.v25437, maskMove73), (EN.Certificate.SharedKeys.v25466, maskMove48), (EN.Certificate.SharedKeys.v25521, maskMove65), (EN.Certificate.SharedKeys.v25579, maskMove49)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex2 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨663, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-1999) 524288, #[(⟨6, 663, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2859, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39471, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04812, maskMove17), (EN.Certificate.SharedKeys.v16709, maskMove74), (EN.Certificate.SharedKeys.v16805, maskMove22), (EN.Certificate.SharedKeys.v18039, maskMove52), (EN.Certificate.SharedKeys.v18184, maskMove23), (EN.Certificate.SharedKeys.v21653, maskMove67), (EN.Certificate.SharedKeys.v21676, maskMove24), (EN.Certificate.SharedKeys.v21941, maskMove53), (EN.Certificate.SharedKeys.v22011, maskMove25), (EN.Certificate.SharedKeys.v18234, maskMove75), (EN.Certificate.SharedKeys.v18325, maskMove30), (EN.Certificate.SharedKeys.v22201, maskMove56), (EN.Certificate.SharedKeys.v22301, maskMove31), (EN.Certificate.SharedKeys.v22334, maskMove69), (EN.Certificate.SharedKeys.v22412, maskMove32), (EN.Certificate.SharedKeys.v24341, maskMove57), (EN.Certificate.SharedKeys.v24389, maskMove33), (EN.Certificate.SharedKeys.v24503, maskMove76), (EN.Certificate.SharedKeys.v24534, maskMove38), (EN.Certificate.SharedKeys.v24779, maskMove60), (EN.Certificate.SharedKeys.v24834, maskMove39), (EN.Certificate.SharedKeys.v25069, maskMove71), (EN.Certificate.SharedKeys.v25108, maskMove40), (EN.Certificate.SharedKeys.v25325, maskMove61), (EN.Certificate.SharedKeys.v25354, maskMove41), (EN.Certificate.SharedKeys.v24908, maskMove77), (EN.Certificate.SharedKeys.v24963, maskMove46), (EN.Certificate.SharedKeys.v25384, maskMove64), (EN.Certificate.SharedKeys.v25420, maskMove47), (EN.Certificate.SharedKeys.v25437, maskMove73), (EN.Certificate.SharedKeys.v25466, maskMove48), (EN.Certificate.SharedKeys.v25521, maskMove65), (EN.Certificate.SharedKeys.v25579, maskMove49)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex3 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨663, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (450527) 33554432, #[(⟨6, 663, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2862, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04811, maskMove17), (EN.Certificate.SharedKeys.v16728, maskMove78), (EN.Certificate.SharedKeys.v16820, maskMove26), (EN.Certificate.SharedKeys.v21689, maskMove54), (EN.Certificate.SharedKeys.v21712, maskMove27), (EN.Certificate.SharedKeys.v18221, maskMove68), (EN.Certificate.SharedKeys.v18304, maskMove28), (EN.Certificate.SharedKeys.v22186, maskMove55), (EN.Certificate.SharedKeys.v22277, maskMove29), (EN.Certificate.SharedKeys.v18234, maskMove75), (EN.Certificate.SharedKeys.v18325, maskMove30), (EN.Certificate.SharedKeys.v22201, maskMove56), (EN.Certificate.SharedKeys.v22301, maskMove31), (EN.Certificate.SharedKeys.v22334, maskMove69), (EN.Certificate.SharedKeys.v22412, maskMove32), (EN.Certificate.SharedKeys.v24341, maskMove57), (EN.Certificate.SharedKeys.v24389, maskMove33), (EN.Certificate.SharedKeys.v24548, maskMove79), (EN.Certificate.SharedKeys.v24577, maskMove42), (EN.Certificate.SharedKeys.v25162, maskMove62), (EN.Certificate.SharedKeys.v25208, maskMove43), (EN.Certificate.SharedKeys.v24893, maskMove72), (EN.Certificate.SharedKeys.v24948, maskMove44), (EN.Certificate.SharedKeys.v25370, maskMove63), (EN.Certificate.SharedKeys.v25406, maskMove45), (EN.Certificate.SharedKeys.v24908, maskMove77), (EN.Certificate.SharedKeys.v24963, maskMove46), (EN.Certificate.SharedKeys.v25384, maskMove64), (EN.Certificate.SharedKeys.v25420, maskMove47), (EN.Certificate.SharedKeys.v25437, maskMove73), (EN.Certificate.SharedKeys.v25466, maskMove48), (EN.Certificate.SharedKeys.v25521, maskMove65), (EN.Certificate.SharedKeys.v25579, maskMove49)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex4 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨663, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-460063) 33554432, #[(⟨6, 663, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39522, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41953, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04810, maskMove17), (EN.Certificate.SharedKeys.v21764, maskMove80), (EN.Certificate.SharedKeys.v24142, maskMove34), (EN.Certificate.SharedKeys.v22106, maskMove58), (EN.Certificate.SharedKeys.v24205, maskMove35), (EN.Certificate.SharedKeys.v24485, maskMove70), (EN.Certificate.SharedKeys.v24522, maskMove36), (EN.Certificate.SharedKeys.v24772, maskMove59), (EN.Certificate.SharedKeys.v24827, maskMove37), (EN.Certificate.SharedKeys.v24503, maskMove76), (EN.Certificate.SharedKeys.v24534, maskMove38), (EN.Certificate.SharedKeys.v24779, maskMove60), (EN.Certificate.SharedKeys.v24834, maskMove39), (EN.Certificate.SharedKeys.v25069, maskMove71), (EN.Certificate.SharedKeys.v25108, maskMove40), (EN.Certificate.SharedKeys.v25325, maskMove61), (EN.Certificate.SharedKeys.v25354, maskMove41), (EN.Certificate.SharedKeys.v24548, maskMove79), (EN.Certificate.SharedKeys.v24577, maskMove42), (EN.Certificate.SharedKeys.v25162, maskMove62), (EN.Certificate.SharedKeys.v25208, maskMove43), (EN.Certificate.SharedKeys.v24893, maskMove72), (EN.Certificate.SharedKeys.v24948, maskMove44), (EN.Certificate.SharedKeys.v25370, maskMove63), (EN.Certificate.SharedKeys.v25406, maskMove45), (EN.Certificate.SharedKeys.v24908, maskMove77), (EN.Certificate.SharedKeys.v24963, maskMove46), (EN.Certificate.SharedKeys.v25384, maskMove64), (EN.Certificate.SharedKeys.v25420, maskMove47), (EN.Certificate.SharedKeys.v25437, maskMove73), (EN.Certificate.SharedKeys.v25466, maskMove48), (EN.Certificate.SharedKeys.v25521, maskMove65), (EN.Certificate.SharedKeys.v25579, maskMove49)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex5 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 3), (0, 3), #[1, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-262167) 67108864, #[(⟨4, 15, 2, 2, #[1, 0, 0, 0]⟩, 1), (⟨4, 15, 2, 2, #[2, 0, 0, 0]⟩, -1), (⟨5, 31, 2, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 3, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 191, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 255, 3, 3, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00418, maskMove81), (EN.Certificate.SharedKeys.v00952, maskMove0), (EN.Certificate.SharedKeys.v01631, maskMove82), (EN.Certificate.SharedKeys.v01631, maskMove83), (EN.Certificate.SharedKeys.v02368, maskMove84), (EN.Certificate.SharedKeys.v02431, maskMove85), (EN.Certificate.SharedKeys.v02939, maskMove86), (EN.Certificate.SharedKeys.v02939, maskMove87), (EN.Certificate.SharedKeys.v03475, maskMove88)]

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
  replayPatternAt 2 ⟨15, (0, 3), (0, 3), #[1, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-84467) 67108864, #[(⟨4, 15, 2, 2, #[1, 0, 0, 0]⟩, 1), (⟨4, 15, 2, 2, #[1, 0, 1, 0]⟩, -1), (⟨5, 59, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 3, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00414, maskMove89), (EN.Certificate.SharedKeys.v01253, maskMove90), (EN.Certificate.SharedKeys.v01631, maskMove82), (EN.Certificate.SharedKeys.v02160, maskMove91), (EN.Certificate.SharedKeys.v02368, maskMove84), (EN.Certificate.SharedKeys.v02635, maskMove92), (EN.Certificate.SharedKeys.v02939, maskMove86), (EN.Certificate.SharedKeys.v03229, maskMove93), (EN.Certificate.SharedKeys.v03475, maskMove88)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-84467) 67108864, #[(⟨4, 15, 2, 2, #[1, 0, 0, 0]⟩, 1), (⟨4, 15, 2, 2, #[1, 0, 1, 0]⟩, -1), (⟨5, 59, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 3, #[1, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 3), (0, 3), #[1, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-345069) 33554432, #[(⟨4, 15, 2, 2, #[1, 0, 0, 0]⟩, 1), (⟨4, 15, 2, 2, #[1, 0, 0, 1]⟩, -1), (⟨5, 185, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 223, 2, 2, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 254, 3, 3, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 3, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00412, maskMove81), (EN.Certificate.SharedKeys.v01839, maskMove94), (EN.Certificate.SharedKeys.v02431, maskMove85), (EN.Certificate.SharedKeys.v02635, maskMove92), (EN.Certificate.SharedKeys.v02939, maskMove86), (EN.Certificate.SharedKeys.v02635, maskMove95), (EN.Certificate.SharedKeys.v02939, maskMove87), (EN.Certificate.SharedKeys.v03229, maskMove93), (EN.Certificate.SharedKeys.v03475, maskMove88)]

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
  replayPatternAt 3 ⟨31, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-158587) 33554432, #[(⟨5, 31, 2, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 31, 2, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 63, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 671, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 127, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 703, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 639, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 671, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 927, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 959, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 767, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1023, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00953, maskMove0), (EN.Certificate.SharedKeys.v03855, maskMove96), (EN.Certificate.SharedKeys.v04181, maskMove97), (EN.Certificate.SharedKeys.v04181, maskMove98), (EN.Certificate.SharedKeys.v04670, maskMove99), (EN.Certificate.SharedKeys.v04853, maskMove100), (EN.Certificate.SharedKeys.v05741, maskMove4), (EN.Certificate.SharedKeys.v05741, maskMove101), (EN.Certificate.SharedKeys.v06911, maskMove8), (EN.Certificate.SharedKeys.v04888, maskMove102), (EN.Certificate.SharedKeys.v05782, maskMove103), (EN.Certificate.SharedKeys.v05782, maskMove104), (EN.Certificate.SharedKeys.v06943, maskMove105), (EN.Certificate.SharedKeys.v07357, maskMove10), (EN.Certificate.SharedKeys.v07982, maskMove12), (EN.Certificate.SharedKeys.v07982, maskMove14), (EN.Certificate.SharedKeys.v08198, maskMove16)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨31, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-1656457) 33554432, #[(⟨5, 31, 2, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 31, 2, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 663, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 703, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 766, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 926, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 927, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 959, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1022, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1023, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00943, maskMove0), (EN.Certificate.SharedKeys.v04820, maskMove106), (EN.Certificate.SharedKeys.v04888, maskMove102), (EN.Certificate.SharedKeys.v05619, maskMove107), (EN.Certificate.SharedKeys.v05782, maskMove103), (EN.Certificate.SharedKeys.v05619, maskMove108), (EN.Certificate.SharedKeys.v05782, maskMove104), (EN.Certificate.SharedKeys.v06743, maskMove109), (EN.Certificate.SharedKeys.v06943, maskMove105), (EN.Certificate.SharedKeys.v07247, maskMove9), (EN.Certificate.SharedKeys.v07357, maskMove10), (EN.Certificate.SharedKeys.v07782, maskMove11), (EN.Certificate.SharedKeys.v07982, maskMove12), (EN.Certificate.SharedKeys.v07782, maskMove13), (EN.Certificate.SharedKeys.v07982, maskMove14), (EN.Certificate.SharedKeys.v08108, maskMove15), (EN.Certificate.SharedKeys.v08198, maskMove16)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex4 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨31, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (615681) 67108864, #[(⟨5, 31, 2, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 31, 2, 2, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 123, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 127, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 635, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 639, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1023, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00948, maskMove110), (EN.Certificate.SharedKeys.v04024, maskMove111), (EN.Certificate.SharedKeys.v04181, maskMove97), (EN.Certificate.SharedKeys.v04597, maskMove112), (EN.Certificate.SharedKeys.v04670, maskMove99), (EN.Certificate.SharedKeys.v05540, maskMove3), (EN.Certificate.SharedKeys.v05741, maskMove4), (EN.Certificate.SharedKeys.v06711, maskMove7), (EN.Certificate.SharedKeys.v06911, maskMove8), (EN.Certificate.SharedKeys.v05619, maskMove107), (EN.Certificate.SharedKeys.v05782, maskMove103), (EN.Certificate.SharedKeys.v06743, maskMove109), (EN.Certificate.SharedKeys.v06943, maskMove105), (EN.Certificate.SharedKeys.v07782, maskMove11), (EN.Certificate.SharedKeys.v07982, maskMove12), (EN.Certificate.SharedKeys.v08108, maskMove15), (EN.Certificate.SharedKeys.v08198, maskMove16)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (615681) 67108864, #[(⟨5, 31, 2, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 31, 2, 2, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 123, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 127, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 635, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 639, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1023, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨31, (0, 3), (0, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-519473) 16777216, #[(⟨5, 31, 2, 2, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 31, 2, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 663, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 671, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 926, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 927, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 703, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 958, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 959, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 766, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1023, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00945, maskMove0), (EN.Certificate.SharedKeys.v04752, maskMove1), (EN.Certificate.SharedKeys.v04853, maskMove100), (EN.Certificate.SharedKeys.v05540, maskMove3), (EN.Certificate.SharedKeys.v05741, maskMove4), (EN.Certificate.SharedKeys.v05540, maskMove5), (EN.Certificate.SharedKeys.v05741, maskMove101), (EN.Certificate.SharedKeys.v06711, maskMove7), (EN.Certificate.SharedKeys.v06911, maskMove8), (EN.Certificate.SharedKeys.v07247, maskMove9), (EN.Certificate.SharedKeys.v07357, maskMove10), (EN.Certificate.SharedKeys.v07782, maskMove11), (EN.Certificate.SharedKeys.v07982, maskMove12), (EN.Certificate.SharedKeys.v07782, maskMove13), (EN.Certificate.SharedKeys.v07982, maskMove14), (EN.Certificate.SharedKeys.v08108, maskMove15), (EN.Certificate.SharedKeys.v08198, maskMove16)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04208
end
