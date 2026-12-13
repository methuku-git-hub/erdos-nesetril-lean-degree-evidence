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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663
public import ENReplay.Keys.P002
public import ENReplay.Keys.P003
public import ENReplay.Keys.P004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
public import ENReplay.Keys.P010
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P032
public import ENReplay.Keys.P037
public import ENReplay.Keys.P038
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import ENReplay.Keys.P043
public import EN.Certificate.ReplayCatalogueKeys.Size6Part001
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P009
public import ENReplay.Keys.P011
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P014
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P022
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCompact.Counts3Part000
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007
public import ENReplay.Keys.P001

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows04224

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
  source := 2359
  destination := 2359
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 3383
  destination := 2863
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 18743
  destination := 2875
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 19767
  destination := 6831
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 133431
  destination := 2875
  witness := ⟨#[0, 2, 4, 1, 3, 6, 5], #[0, 3, 1, 4, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 134455
  destination := 6831
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 149815
  destination := 39471
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 150839
  destination := 39535
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 526647
  destination := 2878
  witness := ⟨#[0, 4, 2, 3, 1, 6, 5], #[0, 4, 2, 3, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 527671
  destination := 39479
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 543031
  destination := 6845
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 544055
  destination := 39543
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 657719
  destination := 6845
  witness := ⟨#[0, 4, 5, 1, 2, 6, 3], #[0, 3, 4, 6, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 658743
  destination := 39543
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 674103
  destination := 39550
  witness := ⟨#[0, 5, 3, 4, 1, 6, 2], #[0, 4, 6, 2, 3, 1, 5]⟩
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
  source := 1050935
  destination := 41953
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1051959
  destination := 41955
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1067319
  destination := 42103
  witness := ⟨#[0, 3, 1, 6, 4, 5, 2], #[0, 2, 6, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1068343
  destination := 42223
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1182007
  destination := 42103
  witness := ⟨#[0, 3, 6, 1, 4, 5, 2], #[0, 3, 6, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1183031
  destination := 42223
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1198391
  destination := 42415
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1199415
  destination := 42479
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1575223
  destination := 42109
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1576247
  destination := 42423
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1591607
  destination := 42235
  witness := ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1592631
  destination := 42487
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1706295
  destination := 42235
  witness := ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1707319
  destination := 42487
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1722679
  destination := 42493
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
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
  source := 3351
  destination := 2545
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 19735
  destination := 6827
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 134423
  destination := 6827
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 150807
  destination := 39533
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 527639
  destination := 39475
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 544023
  destination := 39541
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 658711
  destination := 39541
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 675095
  destination := 41966
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1051927
  destination := 39538
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1068311
  destination := 42222
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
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
  source := 1199383
  destination := 42478
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1576215
  destination := 42422
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1592599
  destination := 42486
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1707287
  destination := 42486
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1723671
  destination := 42494
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 4
  source := 663
  destination := 663
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 18711
  destination := 2859
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 149783
  destination := 39463
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 542999
  destination := 6841
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 674071
  destination := 39548
  witness := ⟨#[0, 5, 3, 4, 1, 6, 2], #[0, 4, 6, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1067287
  destination := 42101
  witness := ⟨#[0, 3, 1, 6, 4, 5, 2], #[0, 2, 6, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1198359
  destination := 42414
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1591575
  destination := 42234
  witness := ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1722647
  destination := 42492
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 526615
  destination := 2862
  witness := ⟨#[0, 4, 2, 3, 1, 6, 5], #[0, 4, 2, 3, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 657687
  destination := 6841
  witness := ⟨#[0, 4, 5, 1, 2, 6, 3], #[0, 3, 4, 6, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1575191
  destination := 42108
  witness := ⟨#[0, 6, 3, 4, 1, 5, 2], #[0, 4, 6, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1706263
  destination := 42234
  witness := ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1050903
  destination := 39522
  witness := ⟨#[2, 1, 3, 4, 5, 0, 6], #[5, 1, 0, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1181975
  destination := 42101
  witness := ⟨#[0, 3, 6, 1, 4, 5, 2], #[0, 3, 6, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 3
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 3
  source := 95
  destination := 63
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 3
  source := 287
  destination := 63
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 3
  source := 351
  destination := 191
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 3
  source := 543
  destination := 207
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 3
  source := 607
  destination := 223
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 3
  source := 799
  destination := 223
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 3
  source := 863
  destination := 255
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 3
  source := 87
  destination := 59
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 3
  source := 343
  destination := 187
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 3
  source := 599
  destination := 221
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 3
  source := 855
  destination := 254
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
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
  source := 791
  destination := 221
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨663, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-642839) 33554432, #[(⟨6, 663, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2359, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6831, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39471, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39550, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41953, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42223, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42415, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42487, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42493, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04821, maskMove0), (EN.Certificate.SharedKeys.v16196, maskMove1), (EN.Certificate.SharedKeys.v16763, maskMove2), (EN.Certificate.SharedKeys.v16808, maskMove3), (EN.Certificate.SharedKeys.v18185, maskMove4), (EN.Certificate.SharedKeys.v16808, maskMove5), (EN.Certificate.SharedKeys.v18185, maskMove6), (EN.Certificate.SharedKeys.v21678, maskMove7), (EN.Certificate.SharedKeys.v22012, maskMove8), (EN.Certificate.SharedKeys.v16827, maskMove9), (EN.Certificate.SharedKeys.v21722, maskMove10), (EN.Certificate.SharedKeys.v18328, maskMove11), (EN.Certificate.SharedKeys.v22305, maskMove12), (EN.Certificate.SharedKeys.v18328, maskMove13), (EN.Certificate.SharedKeys.v22305, maskMove14), (EN.Certificate.SharedKeys.v22419, maskMove15), (EN.Certificate.SharedKeys.v24390, maskMove16), (EN.Certificate.SharedKeys.v24139, maskMove17), (EN.Certificate.SharedKeys.v24206, maskMove18), (EN.Certificate.SharedKeys.v24530, maskMove19), (EN.Certificate.SharedKeys.v24835, maskMove20), (EN.Certificate.SharedKeys.v24530, maskMove21), (EN.Certificate.SharedKeys.v24835, maskMove22), (EN.Certificate.SharedKeys.v25109, maskMove23), (EN.Certificate.SharedKeys.v25355, maskMove24), (EN.Certificate.SharedKeys.v24584, maskMove25), (EN.Certificate.SharedKeys.v25217, maskMove26), (EN.Certificate.SharedKeys.v24965, maskMove27), (EN.Certificate.SharedKeys.v25422, maskMove28), (EN.Certificate.SharedKeys.v24965, maskMove29), (EN.Certificate.SharedKeys.v25422, maskMove30), (EN.Certificate.SharedKeys.v25473, maskMove31), (EN.Certificate.SharedKeys.v25580, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨663, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-2093987) 33554432, #[(⟨6, 663, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6831, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39533, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 41966, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42223, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42478, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42487, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04820, maskMove0), (EN.Certificate.SharedKeys.v16412, maskMove33), (EN.Certificate.SharedKeys.v16763, maskMove2), (EN.Certificate.SharedKeys.v18040, maskMove34), (EN.Certificate.SharedKeys.v18185, maskMove4), (EN.Certificate.SharedKeys.v18040, maskMove35), (EN.Certificate.SharedKeys.v18185, maskMove6), (EN.Certificate.SharedKeys.v21942, maskMove36), (EN.Certificate.SharedKeys.v22012, maskMove8), (EN.Certificate.SharedKeys.v21697, maskMove37), (EN.Certificate.SharedKeys.v21722, maskMove10), (EN.Certificate.SharedKeys.v22205, maskMove38), (EN.Certificate.SharedKeys.v22305, maskMove12), (EN.Certificate.SharedKeys.v22205, maskMove39), (EN.Certificate.SharedKeys.v22305, maskMove14), (EN.Certificate.SharedKeys.v24342, maskMove40), (EN.Certificate.SharedKeys.v24390, maskMove16), (EN.Certificate.SharedKeys.v22097, maskMove41), (EN.Certificate.SharedKeys.v24206, maskMove18), (EN.Certificate.SharedKeys.v24780, maskMove42), (EN.Certificate.SharedKeys.v24835, maskMove20), (EN.Certificate.SharedKeys.v24780, maskMove43), (EN.Certificate.SharedKeys.v24835, maskMove22), (EN.Certificate.SharedKeys.v25326, maskMove44), (EN.Certificate.SharedKeys.v25355, maskMove24), (EN.Certificate.SharedKeys.v25171, maskMove45), (EN.Certificate.SharedKeys.v25217, maskMove26), (EN.Certificate.SharedKeys.v25386, maskMove46), (EN.Certificate.SharedKeys.v25422, maskMove28), (EN.Certificate.SharedKeys.v25386, maskMove47), (EN.Certificate.SharedKeys.v25422, maskMove30), (EN.Certificate.SharedKeys.v25522, maskMove48), (EN.Certificate.SharedKeys.v25580, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex1 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨663, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (613057) 33554432, #[(⟨6, 663, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2859, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39471, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04819, maskMove49), (EN.Certificate.SharedKeys.v16712, maskMove50), (EN.Certificate.SharedKeys.v16808, maskMove3), (EN.Certificate.SharedKeys.v18040, maskMove34), (EN.Certificate.SharedKeys.v18185, maskMove4), (EN.Certificate.SharedKeys.v21656, maskMove51), (EN.Certificate.SharedKeys.v21678, maskMove7), (EN.Certificate.SharedKeys.v21942, maskMove36), (EN.Certificate.SharedKeys.v22012, maskMove8), (EN.Certificate.SharedKeys.v18237, maskMove52), (EN.Certificate.SharedKeys.v18328, maskMove11), (EN.Certificate.SharedKeys.v22205, maskMove38), (EN.Certificate.SharedKeys.v22305, maskMove12), (EN.Certificate.SharedKeys.v22341, maskMove53), (EN.Certificate.SharedKeys.v22419, maskMove15), (EN.Certificate.SharedKeys.v24342, maskMove40), (EN.Certificate.SharedKeys.v24390, maskMove16), (EN.Certificate.SharedKeys.v24495, maskMove54), (EN.Certificate.SharedKeys.v24530, maskMove19), (EN.Certificate.SharedKeys.v24780, maskMove42), (EN.Certificate.SharedKeys.v24835, maskMove20), (EN.Certificate.SharedKeys.v25070, maskMove55), (EN.Certificate.SharedKeys.v25109, maskMove23), (EN.Certificate.SharedKeys.v25326, maskMove44), (EN.Certificate.SharedKeys.v25355, maskMove24), (EN.Certificate.SharedKeys.v24910, maskMove56), (EN.Certificate.SharedKeys.v24965, maskMove27), (EN.Certificate.SharedKeys.v25386, maskMove46), (EN.Certificate.SharedKeys.v25422, maskMove28), (EN.Certificate.SharedKeys.v25444, maskMove57), (EN.Certificate.SharedKeys.v25473, maskMove31), (EN.Certificate.SharedKeys.v25522, maskMove48), (EN.Certificate.SharedKeys.v25580, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex2 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (613057) 33554432, #[(⟨6, 663, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2859, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39471, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨663, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-2767019) 33554432, #[(⟨6, 663, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2862, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39541, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39548, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42235, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42486, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42487, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42492, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04818, maskMove0), (EN.Certificate.SharedKeys.v16734, maskMove58), (EN.Certificate.SharedKeys.v16827, maskMove9), (EN.Certificate.SharedKeys.v21697, maskMove37), (EN.Certificate.SharedKeys.v21722, maskMove10), (EN.Certificate.SharedKeys.v18237, maskMove52), (EN.Certificate.SharedKeys.v18328, maskMove11), (EN.Certificate.SharedKeys.v22205, maskMove38), (EN.Certificate.SharedKeys.v22305, maskMove12), (EN.Certificate.SharedKeys.v18237, maskMove59), (EN.Certificate.SharedKeys.v18328, maskMove13), (EN.Certificate.SharedKeys.v22205, maskMove39), (EN.Certificate.SharedKeys.v22305, maskMove14), (EN.Certificate.SharedKeys.v22341, maskMove53), (EN.Certificate.SharedKeys.v22419, maskMove15), (EN.Certificate.SharedKeys.v24342, maskMove40), (EN.Certificate.SharedKeys.v24390, maskMove16), (EN.Certificate.SharedKeys.v24549, maskMove60), (EN.Certificate.SharedKeys.v24584, maskMove25), (EN.Certificate.SharedKeys.v25171, maskMove45), (EN.Certificate.SharedKeys.v25217, maskMove26), (EN.Certificate.SharedKeys.v24910, maskMove56), (EN.Certificate.SharedKeys.v24965, maskMove27), (EN.Certificate.SharedKeys.v25386, maskMove46), (EN.Certificate.SharedKeys.v25422, maskMove28), (EN.Certificate.SharedKeys.v24910, maskMove61), (EN.Certificate.SharedKeys.v24965, maskMove29), (EN.Certificate.SharedKeys.v25386, maskMove47), (EN.Certificate.SharedKeys.v25422, maskMove30), (EN.Certificate.SharedKeys.v25444, maskMove57), (EN.Certificate.SharedKeys.v25473, maskMove31), (EN.Certificate.SharedKeys.v25522, maskMove48), (EN.Certificate.SharedKeys.v25580, maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex4 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨663, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-5785675) 67108864, #[(⟨6, 663, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39522, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41953, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42103, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42222, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42223, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42414, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42235, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42486, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42487, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42492, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04817, maskMove0), (EN.Certificate.SharedKeys.v21752, maskMove62), (EN.Certificate.SharedKeys.v24139, maskMove17), (EN.Certificate.SharedKeys.v22097, maskMove41), (EN.Certificate.SharedKeys.v24206, maskMove18), (EN.Certificate.SharedKeys.v24495, maskMove54), (EN.Certificate.SharedKeys.v24530, maskMove19), (EN.Certificate.SharedKeys.v24780, maskMove42), (EN.Certificate.SharedKeys.v24835, maskMove20), (EN.Certificate.SharedKeys.v24495, maskMove63), (EN.Certificate.SharedKeys.v24530, maskMove21), (EN.Certificate.SharedKeys.v24780, maskMove43), (EN.Certificate.SharedKeys.v24835, maskMove22), (EN.Certificate.SharedKeys.v25070, maskMove55), (EN.Certificate.SharedKeys.v25109, maskMove23), (EN.Certificate.SharedKeys.v25326, maskMove44), (EN.Certificate.SharedKeys.v25355, maskMove24), (EN.Certificate.SharedKeys.v24549, maskMove60), (EN.Certificate.SharedKeys.v24584, maskMove25), (EN.Certificate.SharedKeys.v25171, maskMove45), (EN.Certificate.SharedKeys.v25217, maskMove26), (EN.Certificate.SharedKeys.v24910, maskMove56), (EN.Certificate.SharedKeys.v24965, maskMove27), (EN.Certificate.SharedKeys.v25386, maskMove46), (EN.Certificate.SharedKeys.v25422, maskMove28), (EN.Certificate.SharedKeys.v24910, maskMove61), (EN.Certificate.SharedKeys.v24965, maskMove29), (EN.Certificate.SharedKeys.v25386, maskMove47), (EN.Certificate.SharedKeys.v25422, maskMove30), (EN.Certificate.SharedKeys.v25444, maskMove57), (EN.Certificate.SharedKeys.v25473, maskMove31), (EN.Certificate.SharedKeys.v25522, maskMove48), (EN.Certificate.SharedKeys.v25580, maskMove32)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex5 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨663, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-2470209) 67108864, #[(⟨6, 663, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2359, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6831, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39471, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39550, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41953, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42223, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42415, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42487, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42493, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04827, maskMove0), (EN.Certificate.SharedKeys.v16198, maskMove1), (EN.Certificate.SharedKeys.v16765, maskMove2), (EN.Certificate.SharedKeys.v16810, maskMove3), (EN.Certificate.SharedKeys.v18187, maskMove4), (EN.Certificate.SharedKeys.v16810, maskMove5), (EN.Certificate.SharedKeys.v18187, maskMove6), (EN.Certificate.SharedKeys.v21679, maskMove7), (EN.Certificate.SharedKeys.v22014, maskMove8), (EN.Certificate.SharedKeys.v16828, maskMove9), (EN.Certificate.SharedKeys.v21725, maskMove10), (EN.Certificate.SharedKeys.v18332, maskMove11), (EN.Certificate.SharedKeys.v22310, maskMove12), (EN.Certificate.SharedKeys.v18332, maskMove13), (EN.Certificate.SharedKeys.v22310, maskMove14), (EN.Certificate.SharedKeys.v22421, maskMove15), (EN.Certificate.SharedKeys.v24394, maskMove16), (EN.Certificate.SharedKeys.v24137, maskMove17), (EN.Certificate.SharedKeys.v24193, maskMove18), (EN.Certificate.SharedKeys.v24535, maskMove19), (EN.Certificate.SharedKeys.v24839, maskMove20), (EN.Certificate.SharedKeys.v24535, maskMove21), (EN.Certificate.SharedKeys.v24839, maskMove22), (EN.Certificate.SharedKeys.v25112, maskMove23), (EN.Certificate.SharedKeys.v25357, maskMove24), (EN.Certificate.SharedKeys.v24587, maskMove25), (EN.Certificate.SharedKeys.v25222, maskMove26), (EN.Certificate.SharedKeys.v24970, maskMove27), (EN.Certificate.SharedKeys.v25425, maskMove28), (EN.Certificate.SharedKeys.v24970, maskMove29), (EN.Certificate.SharedKeys.v25425, maskMove30), (EN.Certificate.SharedKeys.v25475, maskMove31), (EN.Certificate.SharedKeys.v25581, maskMove32)]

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
  replayPatternAt 4 ⟨663, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (3377243) 67108864, #[(⟨6, 663, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6831, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39533, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 41966, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42223, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42478, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42487, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04826, maskMove0), (EN.Certificate.SharedKeys.v16406, maskMove33), (EN.Certificate.SharedKeys.v16765, maskMove2), (EN.Certificate.SharedKeys.v18042, maskMove34), (EN.Certificate.SharedKeys.v18187, maskMove4), (EN.Certificate.SharedKeys.v18042, maskMove35), (EN.Certificate.SharedKeys.v18187, maskMove6), (EN.Certificate.SharedKeys.v21944, maskMove36), (EN.Certificate.SharedKeys.v22014, maskMove8), (EN.Certificate.SharedKeys.v21699, maskMove37), (EN.Certificate.SharedKeys.v21725, maskMove10), (EN.Certificate.SharedKeys.v22210, maskMove38), (EN.Certificate.SharedKeys.v22310, maskMove12), (EN.Certificate.SharedKeys.v22210, maskMove39), (EN.Certificate.SharedKeys.v22310, maskMove14), (EN.Certificate.SharedKeys.v24346, maskMove40), (EN.Certificate.SharedKeys.v24394, maskMove16), (EN.Certificate.SharedKeys.v22093, maskMove41), (EN.Certificate.SharedKeys.v24193, maskMove18), (EN.Certificate.SharedKeys.v24784, maskMove42), (EN.Certificate.SharedKeys.v24839, maskMove20), (EN.Certificate.SharedKeys.v24784, maskMove43), (EN.Certificate.SharedKeys.v24839, maskMove22), (EN.Certificate.SharedKeys.v25328, maskMove44), (EN.Certificate.SharedKeys.v25357, maskMove24), (EN.Certificate.SharedKeys.v25176, maskMove45), (EN.Certificate.SharedKeys.v25222, maskMove26), (EN.Certificate.SharedKeys.v25389, maskMove46), (EN.Certificate.SharedKeys.v25425, maskMove28), (EN.Certificate.SharedKeys.v25389, maskMove47), (EN.Certificate.SharedKeys.v25425, maskMove30), (EN.Certificate.SharedKeys.v25523, maskMove48), (EN.Certificate.SharedKeys.v25581, maskMove32)]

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
  replayPatternAt 4 ⟨663, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-391671) 67108864, #[(⟨6, 663, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2859, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39471, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04825, maskMove49), (EN.Certificate.SharedKeys.v16715, maskMove50), (EN.Certificate.SharedKeys.v16810, maskMove3), (EN.Certificate.SharedKeys.v18042, maskMove34), (EN.Certificate.SharedKeys.v18187, maskMove4), (EN.Certificate.SharedKeys.v21657, maskMove51), (EN.Certificate.SharedKeys.v21679, maskMove7), (EN.Certificate.SharedKeys.v21944, maskMove36), (EN.Certificate.SharedKeys.v22014, maskMove8), (EN.Certificate.SharedKeys.v18241, maskMove52), (EN.Certificate.SharedKeys.v18332, maskMove11), (EN.Certificate.SharedKeys.v22210, maskMove38), (EN.Certificate.SharedKeys.v22310, maskMove12), (EN.Certificate.SharedKeys.v22343, maskMove53), (EN.Certificate.SharedKeys.v22421, maskMove15), (EN.Certificate.SharedKeys.v24346, maskMove40), (EN.Certificate.SharedKeys.v24394, maskMove16), (EN.Certificate.SharedKeys.v24500, maskMove54), (EN.Certificate.SharedKeys.v24535, maskMove19), (EN.Certificate.SharedKeys.v24784, maskMove42), (EN.Certificate.SharedKeys.v24839, maskMove20), (EN.Certificate.SharedKeys.v25073, maskMove55), (EN.Certificate.SharedKeys.v25112, maskMove23), (EN.Certificate.SharedKeys.v25328, maskMove44), (EN.Certificate.SharedKeys.v25357, maskMove24), (EN.Certificate.SharedKeys.v24915, maskMove56), (EN.Certificate.SharedKeys.v24970, maskMove27), (EN.Certificate.SharedKeys.v25389, maskMove46), (EN.Certificate.SharedKeys.v25425, maskMove28), (EN.Certificate.SharedKeys.v25446, maskMove57), (EN.Certificate.SharedKeys.v25475, maskMove31), (EN.Certificate.SharedKeys.v25523, maskMove48), (EN.Certificate.SharedKeys.v25581, maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex2 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-391671) 67108864, #[(⟨6, 663, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2859, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39471, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨663, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-3913265) 67108864, #[(⟨6, 663, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2862, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39541, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39548, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42235, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42486, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42487, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42492, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04824, maskMove0), (EN.Certificate.SharedKeys.v16735, maskMove58), (EN.Certificate.SharedKeys.v16828, maskMove9), (EN.Certificate.SharedKeys.v21699, maskMove37), (EN.Certificate.SharedKeys.v21725, maskMove10), (EN.Certificate.SharedKeys.v18241, maskMove52), (EN.Certificate.SharedKeys.v18332, maskMove11), (EN.Certificate.SharedKeys.v22210, maskMove38), (EN.Certificate.SharedKeys.v22310, maskMove12), (EN.Certificate.SharedKeys.v18241, maskMove59), (EN.Certificate.SharedKeys.v18332, maskMove13), (EN.Certificate.SharedKeys.v22210, maskMove39), (EN.Certificate.SharedKeys.v22310, maskMove14), (EN.Certificate.SharedKeys.v22343, maskMove53), (EN.Certificate.SharedKeys.v22421, maskMove15), (EN.Certificate.SharedKeys.v24346, maskMove40), (EN.Certificate.SharedKeys.v24394, maskMove16), (EN.Certificate.SharedKeys.v24552, maskMove60), (EN.Certificate.SharedKeys.v24587, maskMove25), (EN.Certificate.SharedKeys.v25176, maskMove45), (EN.Certificate.SharedKeys.v25222, maskMove26), (EN.Certificate.SharedKeys.v24915, maskMove56), (EN.Certificate.SharedKeys.v24970, maskMove27), (EN.Certificate.SharedKeys.v25389, maskMove46), (EN.Certificate.SharedKeys.v25425, maskMove28), (EN.Certificate.SharedKeys.v24915, maskMove61), (EN.Certificate.SharedKeys.v24970, maskMove29), (EN.Certificate.SharedKeys.v25389, maskMove47), (EN.Certificate.SharedKeys.v25425, maskMove30), (EN.Certificate.SharedKeys.v25446, maskMove57), (EN.Certificate.SharedKeys.v25475, maskMove31), (EN.Certificate.SharedKeys.v25523, maskMove48), (EN.Certificate.SharedKeys.v25581, maskMove32)]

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
  replayPatternAt 4 ⟨663, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-5472291) 67108864, #[(⟨6, 663, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39522, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41953, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42103, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42222, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42223, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42414, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42235, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42486, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42487, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42492, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04823, maskMove0), (EN.Certificate.SharedKeys.v21755, maskMove62), (EN.Certificate.SharedKeys.v24137, maskMove17), (EN.Certificate.SharedKeys.v22093, maskMove41), (EN.Certificate.SharedKeys.v24193, maskMove18), (EN.Certificate.SharedKeys.v24500, maskMove54), (EN.Certificate.SharedKeys.v24535, maskMove19), (EN.Certificate.SharedKeys.v24784, maskMove42), (EN.Certificate.SharedKeys.v24839, maskMove20), (EN.Certificate.SharedKeys.v24500, maskMove63), (EN.Certificate.SharedKeys.v24535, maskMove21), (EN.Certificate.SharedKeys.v24784, maskMove43), (EN.Certificate.SharedKeys.v24839, maskMove22), (EN.Certificate.SharedKeys.v25073, maskMove55), (EN.Certificate.SharedKeys.v25112, maskMove23), (EN.Certificate.SharedKeys.v25328, maskMove44), (EN.Certificate.SharedKeys.v25357, maskMove24), (EN.Certificate.SharedKeys.v24552, maskMove60), (EN.Certificate.SharedKeys.v24587, maskMove25), (EN.Certificate.SharedKeys.v25176, maskMove45), (EN.Certificate.SharedKeys.v25222, maskMove26), (EN.Certificate.SharedKeys.v24915, maskMove56), (EN.Certificate.SharedKeys.v24970, maskMove27), (EN.Certificate.SharedKeys.v25389, maskMove46), (EN.Certificate.SharedKeys.v25425, maskMove28), (EN.Certificate.SharedKeys.v24915, maskMove61), (EN.Certificate.SharedKeys.v24970, maskMove29), (EN.Certificate.SharedKeys.v25389, maskMove47), (EN.Certificate.SharedKeys.v25425, maskMove30), (EN.Certificate.SharedKeys.v25446, maskMove57), (EN.Certificate.SharedKeys.v25475, maskMove31), (EN.Certificate.SharedKeys.v25523, maskMove48), (EN.Certificate.SharedKeys.v25581, maskMove32)]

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
  replayPatternAt 2 ⟨15, (0, 3), (1, 2), #[1, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-1574029) 16777216, #[(⟨4, 15, 2, 3, #[1, 0, 0, 0]⟩, 1), (⟨4, 15, 2, 3, #[2, 0, 0, 0]⟩, -1), (⟨5, 31, 2, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 4, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 191, 3, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 6, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 255, 3, 7, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00442, maskMove64), (EN.Certificate.SharedKeys.v00980, maskMove65), (EN.Certificate.SharedKeys.v01651, maskMove66), (EN.Certificate.SharedKeys.v01651, maskMove67), (EN.Certificate.SharedKeys.v02383, maskMove68), (EN.Certificate.SharedKeys.v02488, maskMove69), (EN.Certificate.SharedKeys.v02994, maskMove70), (EN.Certificate.SharedKeys.v02994, maskMove71), (EN.Certificate.SharedKeys.v03503, maskMove72)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 3), (1, 2), #[1, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (329721) 67108864, #[(⟨4, 15, 2, 3, #[1, 0, 0, 0]⟩, 1), (⟨4, 15, 2, 3, #[1, 0, 1, 0]⟩, -1), (⟨5, 59, 1, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 3, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 3, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 7, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00438, maskMove73), (EN.Certificate.SharedKeys.v01227, maskMove74), (EN.Certificate.SharedKeys.v01651, maskMove66), (EN.Certificate.SharedKeys.v02176, maskMove75), (EN.Certificate.SharedKeys.v02383, maskMove68), (EN.Certificate.SharedKeys.v02690, maskMove76), (EN.Certificate.SharedKeys.v02994, maskMove70), (EN.Certificate.SharedKeys.v03257, maskMove77), (EN.Certificate.SharedKeys.v03503, maskMove72)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (329721) 67108864, #[(⟨4, 15, 2, 3, #[1, 0, 0, 0]⟩, 1), (⟨4, 15, 2, 3, #[1, 0, 1, 0]⟩, -1), (⟨5, 59, 1, 5, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 3, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 3, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 3, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 7, #[1, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 3), (1, 2), #[1, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-7386271) 16777216, #[(⟨4, 15, 2, 3, #[1, 0, 0, 0]⟩, 1), (⟨4, 15, 2, 3, #[1, 0, 0, 1]⟩, -1), (⟨5, 185, 0, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 6, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 223, 2, 6, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 254, 3, 7, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 7, #[1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00436, maskMove64), (EN.Certificate.SharedKeys.v01892, maskMove78), (EN.Certificate.SharedKeys.v02488, maskMove69), (EN.Certificate.SharedKeys.v02690, maskMove76), (EN.Certificate.SharedKeys.v02994, maskMove70), (EN.Certificate.SharedKeys.v02690, maskMove79), (EN.Certificate.SharedKeys.v02994, maskMove71), (EN.Certificate.SharedKeys.v03257, maskMove77), (EN.Certificate.SharedKeys.v03503, maskMove72)]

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

end EN.Certificate.ReplayDegreeRows.Rows04224
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04240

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
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 319
  destination := 127
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 4
  source := 2111
  destination := 127
  witness := ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 4
  source := 2367
  destination := 639
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 4
  source := 8255
  destination := 671
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 8511
  destination := 703
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 4
  source := 10303
  destination := 703
  witness := ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩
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
  source := 16447
  destination := 671
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 16703
  destination := 703
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 18495
  destination := 703
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 18751
  destination := 767
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 4
  source := 24639
  destination := 927
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 24895
  destination := 959
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 4
  source := 26687
  destination := 959
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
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
  source := 16431
  destination := 663
  witness := ⟨#[0, 2, 3, 5, 1, 4], #[0, 4, 1, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 16687
  destination := 701
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 18479
  destination := 701
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 18735
  destination := 766
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 24623
  destination := 926
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 24879
  destination := 958
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 26671
  destination := 958
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 26927
  destination := 1022
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 3
  source := 31
  destination := 31
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 303
  destination := 123
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 2351
  destination := 635
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 8495
  destination := 701
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 10543
  destination := 766
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 8239
  destination := 663
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 4
  source := 10287
  destination := 701
  witness := ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 4
  source := 663
  destination := 663
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 2359
  destination := 2359
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 3383
  destination := 2863
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 18743
  destination := 2875
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 19767
  destination := 6831
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 133431
  destination := 2875
  witness := ⟨#[0, 2, 4, 1, 3, 6, 5], #[0, 3, 1, 4, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 134455
  destination := 6831
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 149815
  destination := 39471
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 150839
  destination := 39535
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 526647
  destination := 2878
  witness := ⟨#[0, 4, 2, 3, 1, 6, 5], #[0, 4, 2, 3, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 527671
  destination := 39479
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 543031
  destination := 6845
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 544055
  destination := 39543
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 657719
  destination := 6845
  witness := ⟨#[0, 4, 5, 1, 2, 6, 3], #[0, 3, 4, 6, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 658743
  destination := 39543
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 674103
  destination := 39550
  witness := ⟨#[0, 5, 3, 4, 1, 6, 2], #[0, 4, 6, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 675127
  destination := 41967
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1050935
  destination := 41953
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1051959
  destination := 41955
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1067319
  destination := 42103
  witness := ⟨#[0, 3, 1, 6, 4, 5, 2], #[0, 2, 6, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1068343
  destination := 42223
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1182007
  destination := 42103
  witness := ⟨#[0, 3, 6, 1, 4, 5, 2], #[0, 3, 6, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1183031
  destination := 42223
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1198391
  destination := 42415
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1199415
  destination := 42479
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1575223
  destination := 42109
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1576247
  destination := 42423
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1591607
  destination := 42235
  witness := ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1592631
  destination := 42487
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1706295
  destination := 42235
  witness := ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1707319
  destination := 42487
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1722679
  destination := 42493
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 1723703
  destination := 42495
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 3351
  destination := 2545
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 19735
  destination := 6827
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 134423
  destination := 6827
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 150807
  destination := 39533
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 527639
  destination := 39475
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 544023
  destination := 39541
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 658711
  destination := 39541
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 675095
  destination := 41966
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1051927
  destination := 39538
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1068311
  destination := 42222
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1182999
  destination := 42222
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1199383
  destination := 42478
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1576215
  destination := 42422
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1592599
  destination := 42486
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1707287
  destination := 42486
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1723671
  destination := 42494
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 663
  destination := 663
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 18711
  destination := 2859
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 149783
  destination := 39463
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 542999
  destination := 6841
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 674071
  destination := 39548
  witness := ⟨#[0, 5, 3, 4, 1, 6, 2], #[0, 4, 6, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 1067287
  destination := 42101
  witness := ⟨#[0, 3, 1, 6, 4, 5, 2], #[0, 2, 6, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1198359
  destination := 42414
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1591575
  destination := 42234
  witness := ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 1722647
  destination := 42492
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 526615
  destination := 2862
  witness := ⟨#[0, 4, 2, 3, 1, 6, 5], #[0, 4, 2, 3, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 657687
  destination := 6841
  witness := ⟨#[0, 4, 5, 1, 2, 6, 3], #[0, 3, 4, 6, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 1575191
  destination := 42108
  witness := ⟨#[0, 6, 3, 4, 1, 5, 2], #[0, 4, 6, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 1706263
  destination := 42234
  witness := ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 1050903
  destination := 39522
  witness := ⟨#[2, 1, 3, 4, 5, 0, 6], #[5, 1, 0, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 1181975
  destination := 42101
  witness := ⟨#[0, 3, 6, 1, 4, 5, 2], #[0, 3, 6, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 3
  source := 185
  destination := 185
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 873
  destination := 663
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 889
  destination := 761
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 4
  source := 2921
  destination := 923
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 4
  source := 2937
  destination := 1781
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 4
  source := 9065
  destination := 923
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 4
  source := 9081
  destination := 1781
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 4
  source := 11113
  destination := 5873
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 4
  source := 11129
  destination := 5875
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 4
  source := 17257
  destination := 926
  witness := ⟨#[4, 0, 2, 3, 1, 5], #[1, 4, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 4
  source := 17273
  destination := 5911
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 4
  source := 19305
  destination := 1885
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 4
  source := 19321
  destination := 5943
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 4
  source := 25449
  destination := 1885
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 4
  source := 25465
  destination := 5943
  witness := ⟨#[1, 2, 4, 3, 5, 0], #[5, 0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 4
  source := 27497
  destination := 5950
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 4
  source := 27513
  destination := 5951
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 4
  source := 633
  destination := 633
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 4
  source := 2681
  destination := 762
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove115 : CheckedMaskMove where
  level := 4
  source := 8825
  destination := 762
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove116 : CheckedMaskMove where
  level := 4
  source := 10873
  destination := 1788
  witness := ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove117 : CheckedMaskMove where
  level := 4
  source := 17017
  destination := 5907
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove118 : CheckedMaskMove where
  level := 4
  source := 19065
  destination := 5941
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove119 : CheckedMaskMove where
  level := 4
  source := 25209
  destination := 5941
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove120 : CheckedMaskMove where
  level := 4
  source := 27257
  destination := 5949
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove121 : CheckedMaskMove where
  level := 3
  source := 185
  destination := 185
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove122 : CheckedMaskMove where
  level := 4
  source := 2665
  destination := 694
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove123 : CheckedMaskMove where
  level := 4
  source := 10857
  destination := 1780
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove124 : CheckedMaskMove where
  level := 4
  source := 19049
  destination := 1881
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove125 : CheckedMaskMove where
  level := 4
  source := 27241
  destination := 5948
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove126 : CheckedMaskMove where
  level := 4
  source := 17001
  destination := 760
  witness := ⟨#[4, 1, 2, 3, 0, 5], #[4, 1, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove127 : CheckedMaskMove where
  level := 4
  source := 25193
  destination := 1881
  witness := ⟨#[3, 1, 5, 0, 2, 4], #[3, 1, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨31, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-1887001) 67108864, #[(⟨5, 31, 2, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 31, 2, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 63, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 671, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 127, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 703, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 639, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 671, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 927, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 959, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 767, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1023, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00981, maskMove0), (EN.Certificate.SharedKeys.v03865, maskMove1), (EN.Certificate.SharedKeys.v04192, maskMove2), (EN.Certificate.SharedKeys.v04192, maskMove3), (EN.Certificate.SharedKeys.v04679, maskMove4), (EN.Certificate.SharedKeys.v04881, maskMove5), (EN.Certificate.SharedKeys.v05767, maskMove6), (EN.Certificate.SharedKeys.v05767, maskMove7), (EN.Certificate.SharedKeys.v06936, maskMove8), (EN.Certificate.SharedKeys.v04893, maskMove9), (EN.Certificate.SharedKeys.v05793, maskMove10), (EN.Certificate.SharedKeys.v05793, maskMove11), (EN.Certificate.SharedKeys.v06962, maskMove12), (EN.Certificate.SharedKeys.v07380, maskMove13), (EN.Certificate.SharedKeys.v08016, maskMove14), (EN.Certificate.SharedKeys.v08016, maskMove15), (EN.Certificate.SharedKeys.v08218, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨31, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-1425145) 16777216, #[(⟨5, 31, 2, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 31, 2, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 663, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 703, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 766, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 926, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 927, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 959, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1022, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1023, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00971, maskMove0), (EN.Certificate.SharedKeys.v04832, maskMove17), (EN.Certificate.SharedKeys.v04893, maskMove9), (EN.Certificate.SharedKeys.v05633, maskMove18), (EN.Certificate.SharedKeys.v05793, maskMove10), (EN.Certificate.SharedKeys.v05633, maskMove19), (EN.Certificate.SharedKeys.v05793, maskMove11), (EN.Certificate.SharedKeys.v06762, maskMove20), (EN.Certificate.SharedKeys.v06962, maskMove12), (EN.Certificate.SharedKeys.v07270, maskMove21), (EN.Certificate.SharedKeys.v07380, maskMove13), (EN.Certificate.SharedKeys.v07816, maskMove22), (EN.Certificate.SharedKeys.v08016, maskMove14), (EN.Certificate.SharedKeys.v07816, maskMove23), (EN.Certificate.SharedKeys.v08016, maskMove15), (EN.Certificate.SharedKeys.v08128, maskMove24), (EN.Certificate.SharedKeys.v08218, maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex4 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨31, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (204399) 33554432, #[(⟨5, 31, 2, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 31, 2, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 123, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 127, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 635, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 639, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1023, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00976, maskMove25), (EN.Certificate.SharedKeys.v04037, maskMove26), (EN.Certificate.SharedKeys.v04192, maskMove2), (EN.Certificate.SharedKeys.v04608, maskMove27), (EN.Certificate.SharedKeys.v04679, maskMove4), (EN.Certificate.SharedKeys.v05568, maskMove28), (EN.Certificate.SharedKeys.v05767, maskMove6), (EN.Certificate.SharedKeys.v06736, maskMove29), (EN.Certificate.SharedKeys.v06936, maskMove8), (EN.Certificate.SharedKeys.v05633, maskMove18), (EN.Certificate.SharedKeys.v05793, maskMove10), (EN.Certificate.SharedKeys.v06762, maskMove20), (EN.Certificate.SharedKeys.v06962, maskMove12), (EN.Certificate.SharedKeys.v07816, maskMove22), (EN.Certificate.SharedKeys.v08016, maskMove14), (EN.Certificate.SharedKeys.v08128, maskMove24), (EN.Certificate.SharedKeys.v08218, maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (204399) 33554432, #[(⟨5, 31, 2, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 31, 2, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 123, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 127, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 635, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 639, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1023, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨31, (0, 3), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (963625) 67108864, #[(⟨5, 31, 2, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 31, 2, 4, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 663, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 671, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 926, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 927, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 703, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 958, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 959, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 766, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1023, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00973, maskMove0), (EN.Certificate.SharedKeys.v04777, maskMove30), (EN.Certificate.SharedKeys.v04881, maskMove5), (EN.Certificate.SharedKeys.v05568, maskMove28), (EN.Certificate.SharedKeys.v05767, maskMove6), (EN.Certificate.SharedKeys.v05568, maskMove31), (EN.Certificate.SharedKeys.v05767, maskMove7), (EN.Certificate.SharedKeys.v06736, maskMove29), (EN.Certificate.SharedKeys.v06936, maskMove8), (EN.Certificate.SharedKeys.v07270, maskMove21), (EN.Certificate.SharedKeys.v07380, maskMove13), (EN.Certificate.SharedKeys.v07816, maskMove22), (EN.Certificate.SharedKeys.v08016, maskMove14), (EN.Certificate.SharedKeys.v07816, maskMove23), (EN.Certificate.SharedKeys.v08016, maskMove15), (EN.Certificate.SharedKeys.v08128, maskMove24), (EN.Certificate.SharedKeys.v08218, maskMove16)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨663, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-242571) 16777216, #[(⟨6, 663, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2359, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6831, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39471, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39550, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41953, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42223, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42415, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42487, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42493, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04833, maskMove32), (EN.Certificate.SharedKeys.v16199, maskMove33), (EN.Certificate.SharedKeys.v16766, maskMove34), (EN.Certificate.SharedKeys.v16809, maskMove35), (EN.Certificate.SharedKeys.v18189, maskMove36), (EN.Certificate.SharedKeys.v16809, maskMove37), (EN.Certificate.SharedKeys.v18189, maskMove38), (EN.Certificate.SharedKeys.v21680, maskMove39), (EN.Certificate.SharedKeys.v22016, maskMove40), (EN.Certificate.SharedKeys.v16829, maskMove41), (EN.Certificate.SharedKeys.v21723, maskMove42), (EN.Certificate.SharedKeys.v18330, maskMove43), (EN.Certificate.SharedKeys.v22307, maskMove44), (EN.Certificate.SharedKeys.v18330, maskMove45), (EN.Certificate.SharedKeys.v22307, maskMove46), (EN.Certificate.SharedKeys.v22423, maskMove47), (EN.Certificate.SharedKeys.v24395, maskMove48), (EN.Certificate.SharedKeys.v24143, maskMove49), (EN.Certificate.SharedKeys.v24208, maskMove50), (EN.Certificate.SharedKeys.v24533, maskMove51), (EN.Certificate.SharedKeys.v24840, maskMove52), (EN.Certificate.SharedKeys.v24533, maskMove53), (EN.Certificate.SharedKeys.v24840, maskMove54), (EN.Certificate.SharedKeys.v25113, maskMove55), (EN.Certificate.SharedKeys.v25358, maskMove56), (EN.Certificate.SharedKeys.v24588, maskMove57), (EN.Certificate.SharedKeys.v25221, maskMove58), (EN.Certificate.SharedKeys.v24969, maskMove59), (EN.Certificate.SharedKeys.v25424, maskMove60), (EN.Certificate.SharedKeys.v24969, maskMove61), (EN.Certificate.SharedKeys.v25424, maskMove62), (EN.Certificate.SharedKeys.v25476, maskMove63), (EN.Certificate.SharedKeys.v25582, maskMove64)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨663, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-65659) 16777216, #[(⟨6, 663, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6831, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39533, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 41966, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42223, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42478, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42487, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04832, maskMove32), (EN.Certificate.SharedKeys.v16413, maskMove65), (EN.Certificate.SharedKeys.v16766, maskMove34), (EN.Certificate.SharedKeys.v18044, maskMove66), (EN.Certificate.SharedKeys.v18189, maskMove36), (EN.Certificate.SharedKeys.v18044, maskMove67), (EN.Certificate.SharedKeys.v18189, maskMove38), (EN.Certificate.SharedKeys.v21946, maskMove68), (EN.Certificate.SharedKeys.v22016, maskMove40), (EN.Certificate.SharedKeys.v21698, maskMove69), (EN.Certificate.SharedKeys.v21723, maskMove42), (EN.Certificate.SharedKeys.v22207, maskMove70), (EN.Certificate.SharedKeys.v22307, maskMove44), (EN.Certificate.SharedKeys.v22207, maskMove71), (EN.Certificate.SharedKeys.v22307, maskMove46), (EN.Certificate.SharedKeys.v24347, maskMove72), (EN.Certificate.SharedKeys.v24395, maskMove48), (EN.Certificate.SharedKeys.v22100, maskMove73), (EN.Certificate.SharedKeys.v24208, maskMove50), (EN.Certificate.SharedKeys.v24785, maskMove74), (EN.Certificate.SharedKeys.v24840, maskMove52), (EN.Certificate.SharedKeys.v24785, maskMove75), (EN.Certificate.SharedKeys.v24840, maskMove54), (EN.Certificate.SharedKeys.v25329, maskMove76), (EN.Certificate.SharedKeys.v25358, maskMove56), (EN.Certificate.SharedKeys.v25175, maskMove77), (EN.Certificate.SharedKeys.v25221, maskMove58), (EN.Certificate.SharedKeys.v25388, maskMove78), (EN.Certificate.SharedKeys.v25424, maskMove60), (EN.Certificate.SharedKeys.v25388, maskMove79), (EN.Certificate.SharedKeys.v25424, maskMove62), (EN.Certificate.SharedKeys.v25524, maskMove80), (EN.Certificate.SharedKeys.v25582, maskMove64)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex1 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨663, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-96681) 33554432, #[(⟨6, 663, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2859, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39471, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04831, maskMove81), (EN.Certificate.SharedKeys.v16713, maskMove82), (EN.Certificate.SharedKeys.v16809, maskMove35), (EN.Certificate.SharedKeys.v18044, maskMove66), (EN.Certificate.SharedKeys.v18189, maskMove36), (EN.Certificate.SharedKeys.v21658, maskMove83), (EN.Certificate.SharedKeys.v21680, maskMove39), (EN.Certificate.SharedKeys.v21946, maskMove68), (EN.Certificate.SharedKeys.v22016, maskMove40), (EN.Certificate.SharedKeys.v18239, maskMove84), (EN.Certificate.SharedKeys.v18330, maskMove43), (EN.Certificate.SharedKeys.v22207, maskMove70), (EN.Certificate.SharedKeys.v22307, maskMove44), (EN.Certificate.SharedKeys.v22345, maskMove85), (EN.Certificate.SharedKeys.v22423, maskMove47), (EN.Certificate.SharedKeys.v24347, maskMove72), (EN.Certificate.SharedKeys.v24395, maskMove48), (EN.Certificate.SharedKeys.v24498, maskMove86), (EN.Certificate.SharedKeys.v24533, maskMove51), (EN.Certificate.SharedKeys.v24785, maskMove74), (EN.Certificate.SharedKeys.v24840, maskMove52), (EN.Certificate.SharedKeys.v25074, maskMove87), (EN.Certificate.SharedKeys.v25113, maskMove55), (EN.Certificate.SharedKeys.v25329, maskMove76), (EN.Certificate.SharedKeys.v25358, maskMove56), (EN.Certificate.SharedKeys.v24914, maskMove88), (EN.Certificate.SharedKeys.v24969, maskMove59), (EN.Certificate.SharedKeys.v25388, maskMove78), (EN.Certificate.SharedKeys.v25424, maskMove60), (EN.Certificate.SharedKeys.v25447, maskMove89), (EN.Certificate.SharedKeys.v25476, maskMove63), (EN.Certificate.SharedKeys.v25524, maskMove80), (EN.Certificate.SharedKeys.v25582, maskMove64)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex2 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-96681) 33554432, #[(⟨6, 663, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2859, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39471, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨663, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-1400453) 33554432, #[(⟨6, 663, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2862, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39541, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39548, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42235, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42486, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42487, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42492, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04830, maskMove32), (EN.Certificate.SharedKeys.v16737, maskMove90), (EN.Certificate.SharedKeys.v16829, maskMove41), (EN.Certificate.SharedKeys.v21698, maskMove69), (EN.Certificate.SharedKeys.v21723, maskMove42), (EN.Certificate.SharedKeys.v18239, maskMove84), (EN.Certificate.SharedKeys.v18330, maskMove43), (EN.Certificate.SharedKeys.v22207, maskMove70), (EN.Certificate.SharedKeys.v22307, maskMove44), (EN.Certificate.SharedKeys.v18239, maskMove91), (EN.Certificate.SharedKeys.v18330, maskMove45), (EN.Certificate.SharedKeys.v22207, maskMove71), (EN.Certificate.SharedKeys.v22307, maskMove46), (EN.Certificate.SharedKeys.v22345, maskMove85), (EN.Certificate.SharedKeys.v22423, maskMove47), (EN.Certificate.SharedKeys.v24347, maskMove72), (EN.Certificate.SharedKeys.v24395, maskMove48), (EN.Certificate.SharedKeys.v24554, maskMove92), (EN.Certificate.SharedKeys.v24588, maskMove57), (EN.Certificate.SharedKeys.v25175, maskMove77), (EN.Certificate.SharedKeys.v25221, maskMove58), (EN.Certificate.SharedKeys.v24914, maskMove88), (EN.Certificate.SharedKeys.v24969, maskMove59), (EN.Certificate.SharedKeys.v25388, maskMove78), (EN.Certificate.SharedKeys.v25424, maskMove60), (EN.Certificate.SharedKeys.v24914, maskMove93), (EN.Certificate.SharedKeys.v24969, maskMove61), (EN.Certificate.SharedKeys.v25388, maskMove79), (EN.Certificate.SharedKeys.v25424, maskMove62), (EN.Certificate.SharedKeys.v25447, maskMove89), (EN.Certificate.SharedKeys.v25476, maskMove63), (EN.Certificate.SharedKeys.v25524, maskMove80), (EN.Certificate.SharedKeys.v25582, maskMove64)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex4 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨663, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-505455) 67108864, #[(⟨6, 663, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39522, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41953, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42103, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42222, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42223, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42414, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42235, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42486, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42487, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42492, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04829, maskMove32), (EN.Certificate.SharedKeys.v21757, maskMove94), (EN.Certificate.SharedKeys.v24143, maskMove49), (EN.Certificate.SharedKeys.v22100, maskMove73), (EN.Certificate.SharedKeys.v24208, maskMove50), (EN.Certificate.SharedKeys.v24498, maskMove86), (EN.Certificate.SharedKeys.v24533, maskMove51), (EN.Certificate.SharedKeys.v24785, maskMove74), (EN.Certificate.SharedKeys.v24840, maskMove52), (EN.Certificate.SharedKeys.v24498, maskMove95), (EN.Certificate.SharedKeys.v24533, maskMove53), (EN.Certificate.SharedKeys.v24785, maskMove75), (EN.Certificate.SharedKeys.v24840, maskMove54), (EN.Certificate.SharedKeys.v25074, maskMove87), (EN.Certificate.SharedKeys.v25113, maskMove55), (EN.Certificate.SharedKeys.v25329, maskMove76), (EN.Certificate.SharedKeys.v25358, maskMove56), (EN.Certificate.SharedKeys.v24554, maskMove92), (EN.Certificate.SharedKeys.v24588, maskMove57), (EN.Certificate.SharedKeys.v25175, maskMove77), (EN.Certificate.SharedKeys.v25221, maskMove58), (EN.Certificate.SharedKeys.v24914, maskMove88), (EN.Certificate.SharedKeys.v24969, maskMove59), (EN.Certificate.SharedKeys.v25388, maskMove78), (EN.Certificate.SharedKeys.v25424, maskMove60), (EN.Certificate.SharedKeys.v24914, maskMove93), (EN.Certificate.SharedKeys.v24969, maskMove61), (EN.Certificate.SharedKeys.v25388, maskMove79), (EN.Certificate.SharedKeys.v25424, maskMove62), (EN.Certificate.SharedKeys.v25447, maskMove89), (EN.Certificate.SharedKeys.v25476, maskMove63), (EN.Certificate.SharedKeys.v25524, maskMove80), (EN.Certificate.SharedKeys.v25582, maskMove64)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex5 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-935351) 16777216, #[(⟨5, 185, 3, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 185, 3, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 663, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1781, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 5873, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 926, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5943, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 5950, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01911, maskMove96), (EN.Certificate.SharedKeys.v04839, maskMove97), (EN.Certificate.SharedKeys.v06141, maskMove98), (EN.Certificate.SharedKeys.v07214, maskMove99), (EN.Certificate.SharedKeys.v08766, maskMove100), (EN.Certificate.SharedKeys.v07214, maskMove101), (EN.Certificate.SharedKeys.v08766, maskMove102), (EN.Certificate.SharedKeys.v11968, maskMove103), (EN.Certificate.SharedKeys.v12065, maskMove104), (EN.Certificate.SharedKeys.v07280, maskMove105), (EN.Certificate.SharedKeys.v12439, maskMove106), (EN.Certificate.SharedKeys.v10050, maskMove107), (EN.Certificate.SharedKeys.v12739, maskMove108), (EN.Certificate.SharedKeys.v10050, maskMove109), (EN.Certificate.SharedKeys.v12739, maskMove110), (EN.Certificate.SharedKeys.v13130, maskMove111), (EN.Certificate.SharedKeys.v13347, maskMove112)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-2843575) 67108864, #[(⟨5, 185, 3, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 185, 3, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 633, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1781, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1788, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 5943, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 5949, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01915, maskMove96), (EN.Certificate.SharedKeys.v04518, maskMove113), (EN.Certificate.SharedKeys.v06141, maskMove98), (EN.Certificate.SharedKeys.v06302, maskMove114), (EN.Certificate.SharedKeys.v08766, maskMove100), (EN.Certificate.SharedKeys.v06302, maskMove115), (EN.Certificate.SharedKeys.v08766, maskMove102), (EN.Certificate.SharedKeys.v09127, maskMove116), (EN.Certificate.SharedKeys.v12065, maskMove104), (EN.Certificate.SharedKeys.v12289, maskMove117), (EN.Certificate.SharedKeys.v12439, maskMove106), (EN.Certificate.SharedKeys.v12569, maskMove118), (EN.Certificate.SharedKeys.v12739, maskMove108), (EN.Certificate.SharedKeys.v12569, maskMove119), (EN.Certificate.SharedKeys.v12739, maskMove110), (EN.Certificate.SharedKeys.v12988, maskMove120), (EN.Certificate.SharedKeys.v13347, maskMove112)]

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
  replayPatternAt 3 ⟨185, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (42339) 8388608, #[(⟨5, 185, 3, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 185, 3, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 694, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5873, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5948, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5950, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01910, maskMove121), (EN.Certificate.SharedKeys.v05196, maskMove122), (EN.Certificate.SharedKeys.v06302, maskMove114), (EN.Certificate.SharedKeys.v07214, maskMove99), (EN.Certificate.SharedKeys.v08766, maskMove100), (EN.Certificate.SharedKeys.v08573, maskMove123), (EN.Certificate.SharedKeys.v09127, maskMove116), (EN.Certificate.SharedKeys.v11968, maskMove103), (EN.Certificate.SharedKeys.v12065, maskMove104), (EN.Certificate.SharedKeys.v09605, maskMove124), (EN.Certificate.SharedKeys.v12569, maskMove118), (EN.Certificate.SharedKeys.v10050, maskMove107), (EN.Certificate.SharedKeys.v12739, maskMove108), (EN.Certificate.SharedKeys.v12821, maskMove125), (EN.Certificate.SharedKeys.v12988, maskMove120), (EN.Certificate.SharedKeys.v13130, maskMove111), (EN.Certificate.SharedKeys.v13347, maskMove112)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (42339) 8388608, #[(⟨5, 185, 3, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 185, 3, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 694, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5873, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5948, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5950, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-438177) 33554432, #[(⟨5, 185, 3, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 185, 3, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 760, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1885, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5941, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 5943, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 5948, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5950, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01909, maskMove96), (EN.Certificate.SharedKeys.v05972, maskMove126), (EN.Certificate.SharedKeys.v12289, maskMove117), (EN.Certificate.SharedKeys.v07280, maskMove105), (EN.Certificate.SharedKeys.v12439, maskMove106), (EN.Certificate.SharedKeys.v09605, maskMove124), (EN.Certificate.SharedKeys.v12569, maskMove118), (EN.Certificate.SharedKeys.v10050, maskMove107), (EN.Certificate.SharedKeys.v12739, maskMove108), (EN.Certificate.SharedKeys.v09605, maskMove127), (EN.Certificate.SharedKeys.v12569, maskMove119), (EN.Certificate.SharedKeys.v10050, maskMove109), (EN.Certificate.SharedKeys.v12739, maskMove110), (EN.Certificate.SharedKeys.v12821, maskMove125), (EN.Certificate.SharedKeys.v12988, maskMove120), (EN.Certificate.SharedKeys.v13130, maskMove111), (EN.Certificate.SharedKeys.v13347, maskMove112)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04240
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04256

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
  source := 2359
  destination := 2359
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 3383
  destination := 2863
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 18743
  destination := 2875
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 19767
  destination := 6831
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 133431
  destination := 2875
  witness := ⟨#[0, 2, 4, 1, 3, 6, 5], #[0, 3, 1, 4, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 134455
  destination := 6831
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 149815
  destination := 39471
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 150839
  destination := 39535
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 526647
  destination := 2878
  witness := ⟨#[0, 4, 2, 3, 1, 6, 5], #[0, 4, 2, 3, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 527671
  destination := 39479
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 543031
  destination := 6845
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 544055
  destination := 39543
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 657719
  destination := 6845
  witness := ⟨#[0, 4, 5, 1, 2, 6, 3], #[0, 3, 4, 6, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 658743
  destination := 39543
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 674103
  destination := 39550
  witness := ⟨#[0, 5, 3, 4, 1, 6, 2], #[0, 4, 6, 2, 3, 1, 5]⟩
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
  source := 1050935
  destination := 41953
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1051959
  destination := 41955
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1067319
  destination := 42103
  witness := ⟨#[0, 3, 1, 6, 4, 5, 2], #[0, 2, 6, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1068343
  destination := 42223
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1182007
  destination := 42103
  witness := ⟨#[0, 3, 6, 1, 4, 5, 2], #[0, 3, 6, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1183031
  destination := 42223
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1198391
  destination := 42415
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1199415
  destination := 42479
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1575223
  destination := 42109
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1576247
  destination := 42423
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1591607
  destination := 42235
  witness := ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1592631
  destination := 42487
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1706295
  destination := 42235
  witness := ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1707319
  destination := 42487
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1722679
  destination := 42493
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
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
  source := 3351
  destination := 2545
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 19735
  destination := 6827
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 134423
  destination := 6827
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 150807
  destination := 39533
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 527639
  destination := 39475
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 544023
  destination := 39541
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 658711
  destination := 39541
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 675095
  destination := 41966
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1051927
  destination := 39538
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1068311
  destination := 42222
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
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
  source := 1199383
  destination := 42478
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1576215
  destination := 42422
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1592599
  destination := 42486
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1707287
  destination := 42486
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1723671
  destination := 42494
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 4
  source := 663
  destination := 663
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 18711
  destination := 2859
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 149783
  destination := 39463
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 542999
  destination := 6841
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 674071
  destination := 39548
  witness := ⟨#[0, 5, 3, 4, 1, 6, 2], #[0, 4, 6, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1067287
  destination := 42101
  witness := ⟨#[0, 3, 1, 6, 4, 5, 2], #[0, 2, 6, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1198359
  destination := 42414
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1591575
  destination := 42234
  witness := ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1722647
  destination := 42492
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 526615
  destination := 2862
  witness := ⟨#[0, 4, 2, 3, 1, 6, 5], #[0, 4, 2, 3, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 657687
  destination := 6841
  witness := ⟨#[0, 4, 5, 1, 2, 6, 3], #[0, 3, 4, 6, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1575191
  destination := 42108
  witness := ⟨#[0, 6, 3, 4, 1, 5, 2], #[0, 4, 6, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1706263
  destination := 42234
  witness := ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1050903
  destination := 39522
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1181975
  destination := 42101
  witness := ⟨#[0, 3, 6, 1, 4, 5, 2], #[0, 3, 6, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 3
  source := 185
  destination := 185
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 873
  destination := 663
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 889
  destination := 761
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 2921
  destination := 923
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 2937
  destination := 1781
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 9065
  destination := 923
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 9081
  destination := 1781
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 11113
  destination := 5873
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 11129
  destination := 5875
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 17257
  destination := 926
  witness := ⟨#[4, 0, 2, 3, 1, 5], #[1, 4, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 17273
  destination := 5911
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 19305
  destination := 1885
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 19321
  destination := 5943
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 25449
  destination := 1885
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 25465
  destination := 5943
  witness := ⟨#[1, 2, 4, 3, 5, 0], #[5, 0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 27497
  destination := 5950
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 27513
  destination := 5951
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 633
  destination := 633
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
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
  source := 8825
  destination := 762
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 10873
  destination := 1788
  witness := ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 17017
  destination := 5907
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 19065
  destination := 5941
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 25209
  destination := 5941
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 27257
  destination := 5949
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 3
  source := 185
  destination := 185
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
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
  source := 10857
  destination := 1780
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 19049
  destination := 1881
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 27241
  destination := 5948
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 17001
  destination := 760
  witness := ⟨#[4, 1, 2, 3, 0, 5], #[4, 1, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 25193
  destination := 1881
  witness := ⟨#[3, 1, 5, 0, 2, 4], #[3, 1, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 1050935
  destination := 41953
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 1592631
  destination := 42487
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 1707319
  destination := 42487
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 1592599
  destination := 42486
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 1707287
  destination := 42486
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨663, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-469269) 67108864, #[(⟨6, 663, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2359, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6831, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39471, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39550, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41953, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42223, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42415, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42487, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42493, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04839, maskMove0), (EN.Certificate.SharedKeys.v16200, maskMove1), (EN.Certificate.SharedKeys.v16770, maskMove2), (EN.Certificate.SharedKeys.v16814, maskMove3), (EN.Certificate.SharedKeys.v18194, maskMove4), (EN.Certificate.SharedKeys.v16814, maskMove5), (EN.Certificate.SharedKeys.v18194, maskMove6), (EN.Certificate.SharedKeys.v21681, maskMove7), (EN.Certificate.SharedKeys.v22021, maskMove8), (EN.Certificate.SharedKeys.v16830, maskMove9), (EN.Certificate.SharedKeys.v21731, maskMove10), (EN.Certificate.SharedKeys.v18342, maskMove11), (EN.Certificate.SharedKeys.v22325, maskMove12), (EN.Certificate.SharedKeys.v18342, maskMove13), (EN.Certificate.SharedKeys.v22325, maskMove14), (EN.Certificate.SharedKeys.v22428, maskMove15), (EN.Certificate.SharedKeys.v24409, maskMove16), (EN.Certificate.SharedKeys.v24136, maskMove17), (EN.Certificate.SharedKeys.v24190, maskMove18), (EN.Certificate.SharedKeys.v24542, maskMove19), (EN.Certificate.SharedKeys.v24853, maskMove20), (EN.Certificate.SharedKeys.v24542, maskMove21), (EN.Certificate.SharedKeys.v24853, maskMove22), (EN.Certificate.SharedKeys.v25122, maskMove23), (EN.Certificate.SharedKeys.v25359, maskMove24), (EN.Certificate.SharedKeys.v24596, maskMove25), (EN.Certificate.SharedKeys.v25237, maskMove26), (EN.Certificate.SharedKeys.v24985, maskMove27), (EN.Certificate.SharedKeys.v25426, maskMove28), (EN.Certificate.SharedKeys.v24985, maskMove29), (EN.Certificate.SharedKeys.v25426, maskMove30), (EN.Certificate.SharedKeys.v25477, maskMove31), (EN.Certificate.SharedKeys.v25583, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨663, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (1472529) 33554432, #[(⟨6, 663, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6831, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39533, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 41966, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42223, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42478, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42487, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04838, maskMove0), (EN.Certificate.SharedKeys.v16403, maskMove33), (EN.Certificate.SharedKeys.v16770, maskMove2), (EN.Certificate.SharedKeys.v18049, maskMove34), (EN.Certificate.SharedKeys.v18194, maskMove4), (EN.Certificate.SharedKeys.v18049, maskMove35), (EN.Certificate.SharedKeys.v18194, maskMove6), (EN.Certificate.SharedKeys.v21951, maskMove36), (EN.Certificate.SharedKeys.v22021, maskMove8), (EN.Certificate.SharedKeys.v21704, maskMove37), (EN.Certificate.SharedKeys.v21731, maskMove10), (EN.Certificate.SharedKeys.v22225, maskMove38), (EN.Certificate.SharedKeys.v22325, maskMove12), (EN.Certificate.SharedKeys.v22225, maskMove39), (EN.Certificate.SharedKeys.v22325, maskMove14), (EN.Certificate.SharedKeys.v24361, maskMove40), (EN.Certificate.SharedKeys.v24409, maskMove16), (EN.Certificate.SharedKeys.v22092, maskMove41), (EN.Certificate.SharedKeys.v24190, maskMove18), (EN.Certificate.SharedKeys.v24798, maskMove42), (EN.Certificate.SharedKeys.v24853, maskMove20), (EN.Certificate.SharedKeys.v24798, maskMove43), (EN.Certificate.SharedKeys.v24853, maskMove22), (EN.Certificate.SharedKeys.v25330, maskMove44), (EN.Certificate.SharedKeys.v25359, maskMove24), (EN.Certificate.SharedKeys.v25191, maskMove45), (EN.Certificate.SharedKeys.v25237, maskMove26), (EN.Certificate.SharedKeys.v25390, maskMove46), (EN.Certificate.SharedKeys.v25426, maskMove28), (EN.Certificate.SharedKeys.v25390, maskMove47), (EN.Certificate.SharedKeys.v25426, maskMove30), (EN.Certificate.SharedKeys.v25525, maskMove48), (EN.Certificate.SharedKeys.v25583, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex1 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨663, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (47745) 33554432, #[(⟨6, 663, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2859, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39471, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04837, maskMove49), (EN.Certificate.SharedKeys.v16721, maskMove50), (EN.Certificate.SharedKeys.v16814, maskMove3), (EN.Certificate.SharedKeys.v18049, maskMove34), (EN.Certificate.SharedKeys.v18194, maskMove4), (EN.Certificate.SharedKeys.v21660, maskMove51), (EN.Certificate.SharedKeys.v21681, maskMove7), (EN.Certificate.SharedKeys.v21951, maskMove36), (EN.Certificate.SharedKeys.v22021, maskMove8), (EN.Certificate.SharedKeys.v18251, maskMove52), (EN.Certificate.SharedKeys.v18342, maskMove11), (EN.Certificate.SharedKeys.v22225, maskMove38), (EN.Certificate.SharedKeys.v22325, maskMove12), (EN.Certificate.SharedKeys.v22350, maskMove53), (EN.Certificate.SharedKeys.v22428, maskMove15), (EN.Certificate.SharedKeys.v24361, maskMove40), (EN.Certificate.SharedKeys.v24409, maskMove16), (EN.Certificate.SharedKeys.v24515, maskMove54), (EN.Certificate.SharedKeys.v24542, maskMove19), (EN.Certificate.SharedKeys.v24798, maskMove42), (EN.Certificate.SharedKeys.v24853, maskMove20), (EN.Certificate.SharedKeys.v25083, maskMove55), (EN.Certificate.SharedKeys.v25122, maskMove23), (EN.Certificate.SharedKeys.v25330, maskMove44), (EN.Certificate.SharedKeys.v25359, maskMove24), (EN.Certificate.SharedKeys.v24930, maskMove56), (EN.Certificate.SharedKeys.v24985, maskMove27), (EN.Certificate.SharedKeys.v25390, maskMove46), (EN.Certificate.SharedKeys.v25426, maskMove28), (EN.Certificate.SharedKeys.v25448, maskMove57), (EN.Certificate.SharedKeys.v25477, maskMove31), (EN.Certificate.SharedKeys.v25525, maskMove48), (EN.Certificate.SharedKeys.v25583, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex2 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (47745) 33554432, #[(⟨6, 663, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2859, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39471, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨663, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-221953) 16777216, #[(⟨6, 663, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2862, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39541, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39548, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42235, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42486, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42487, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42492, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04836, maskMove0), (EN.Certificate.SharedKeys.v16738, maskMove58), (EN.Certificate.SharedKeys.v16830, maskMove9), (EN.Certificate.SharedKeys.v21704, maskMove37), (EN.Certificate.SharedKeys.v21731, maskMove10), (EN.Certificate.SharedKeys.v18251, maskMove52), (EN.Certificate.SharedKeys.v18342, maskMove11), (EN.Certificate.SharedKeys.v22225, maskMove38), (EN.Certificate.SharedKeys.v22325, maskMove12), (EN.Certificate.SharedKeys.v18251, maskMove59), (EN.Certificate.SharedKeys.v18342, maskMove13), (EN.Certificate.SharedKeys.v22225, maskMove39), (EN.Certificate.SharedKeys.v22325, maskMove14), (EN.Certificate.SharedKeys.v22350, maskMove53), (EN.Certificate.SharedKeys.v22428, maskMove15), (EN.Certificate.SharedKeys.v24361, maskMove40), (EN.Certificate.SharedKeys.v24409, maskMove16), (EN.Certificate.SharedKeys.v24558, maskMove60), (EN.Certificate.SharedKeys.v24596, maskMove25), (EN.Certificate.SharedKeys.v25191, maskMove45), (EN.Certificate.SharedKeys.v25237, maskMove26), (EN.Certificate.SharedKeys.v24930, maskMove56), (EN.Certificate.SharedKeys.v24985, maskMove27), (EN.Certificate.SharedKeys.v25390, maskMove46), (EN.Certificate.SharedKeys.v25426, maskMove28), (EN.Certificate.SharedKeys.v24930, maskMove61), (EN.Certificate.SharedKeys.v24985, maskMove29), (EN.Certificate.SharedKeys.v25390, maskMove47), (EN.Certificate.SharedKeys.v25426, maskMove30), (EN.Certificate.SharedKeys.v25448, maskMove57), (EN.Certificate.SharedKeys.v25477, maskMove31), (EN.Certificate.SharedKeys.v25525, maskMove48), (EN.Certificate.SharedKeys.v25583, maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex4 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨663, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-784611) 8388608, #[(⟨6, 663, 7, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39522, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41953, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42103, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42222, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42223, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42414, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42235, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42486, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42487, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42492, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04835, maskMove0), (EN.Certificate.SharedKeys.v21758, maskMove62), (EN.Certificate.SharedKeys.v24136, maskMove17), (EN.Certificate.SharedKeys.v22092, maskMove41), (EN.Certificate.SharedKeys.v24190, maskMove18), (EN.Certificate.SharedKeys.v24515, maskMove54), (EN.Certificate.SharedKeys.v24542, maskMove19), (EN.Certificate.SharedKeys.v24798, maskMove42), (EN.Certificate.SharedKeys.v24853, maskMove20), (EN.Certificate.SharedKeys.v24515, maskMove63), (EN.Certificate.SharedKeys.v24542, maskMove21), (EN.Certificate.SharedKeys.v24798, maskMove43), (EN.Certificate.SharedKeys.v24853, maskMove22), (EN.Certificate.SharedKeys.v25083, maskMove55), (EN.Certificate.SharedKeys.v25122, maskMove23), (EN.Certificate.SharedKeys.v25330, maskMove44), (EN.Certificate.SharedKeys.v25359, maskMove24), (EN.Certificate.SharedKeys.v24558, maskMove60), (EN.Certificate.SharedKeys.v24596, maskMove25), (EN.Certificate.SharedKeys.v25191, maskMove45), (EN.Certificate.SharedKeys.v25237, maskMove26), (EN.Certificate.SharedKeys.v24930, maskMove56), (EN.Certificate.SharedKeys.v24985, maskMove27), (EN.Certificate.SharedKeys.v25390, maskMove46), (EN.Certificate.SharedKeys.v25426, maskMove28), (EN.Certificate.SharedKeys.v24930, maskMove61), (EN.Certificate.SharedKeys.v24985, maskMove29), (EN.Certificate.SharedKeys.v25390, maskMove47), (EN.Certificate.SharedKeys.v25426, maskMove30), (EN.Certificate.SharedKeys.v25448, maskMove57), (EN.Certificate.SharedKeys.v25477, maskMove31), (EN.Certificate.SharedKeys.v25525, maskMove48), (EN.Certificate.SharedKeys.v25583, maskMove32)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex5 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 4), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-3659843) 67108864, #[(⟨5, 185, 3, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 185, 3, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 663, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1781, 4, 10, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 5873, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 4, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 926, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 8, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5943, 8, 12, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 5950, 8, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01948, maskMove64), (EN.Certificate.SharedKeys.v04845, maskMove65), (EN.Certificate.SharedKeys.v06160, maskMove66), (EN.Certificate.SharedKeys.v07208, maskMove67), (EN.Certificate.SharedKeys.v08801, maskMove68), (EN.Certificate.SharedKeys.v07208, maskMove69), (EN.Certificate.SharedKeys.v08801, maskMove70), (EN.Certificate.SharedKeys.v11980, maskMove71), (EN.Certificate.SharedKeys.v12082, maskMove72), (EN.Certificate.SharedKeys.v07291, maskMove73), (EN.Certificate.SharedKeys.v12422, maskMove74), (EN.Certificate.SharedKeys.v10029, maskMove75), (EN.Certificate.SharedKeys.v12745, maskMove76), (EN.Certificate.SharedKeys.v10029, maskMove77), (EN.Certificate.SharedKeys.v12745, maskMove78), (EN.Certificate.SharedKeys.v13134, maskMove79), (EN.Certificate.SharedKeys.v13360, maskMove80)]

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
  replayPatternAt 3 ⟨185, (0, 4), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-371465) 67108864, #[(⟨5, 185, 3, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 185, 3, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 633, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 6, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1781, 4, 10, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1788, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 4, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 8, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 10, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 5943, 8, 12, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 5949, 8, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01952, maskMove64), (EN.Certificate.SharedKeys.v04536, maskMove81), (EN.Certificate.SharedKeys.v06160, maskMove66), (EN.Certificate.SharedKeys.v06316, maskMove82), (EN.Certificate.SharedKeys.v08801, maskMove68), (EN.Certificate.SharedKeys.v06316, maskMove83), (EN.Certificate.SharedKeys.v08801, maskMove70), (EN.Certificate.SharedKeys.v09132, maskMove84), (EN.Certificate.SharedKeys.v12082, maskMove72), (EN.Certificate.SharedKeys.v12316, maskMove85), (EN.Certificate.SharedKeys.v12422, maskMove74), (EN.Certificate.SharedKeys.v12580, maskMove86), (EN.Certificate.SharedKeys.v12745, maskMove76), (EN.Certificate.SharedKeys.v12580, maskMove87), (EN.Certificate.SharedKeys.v12745, maskMove78), (EN.Certificate.SharedKeys.v13001, maskMove88), (EN.Certificate.SharedKeys.v13360, maskMove80)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 4), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-235997) 67108864, #[(⟨5, 185, 3, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 185, 3, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 694, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5873, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 4, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 8, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5948, 8, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5950, 8, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 8, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01947, maskMove89), (EN.Certificate.SharedKeys.v05133, maskMove90), (EN.Certificate.SharedKeys.v06316, maskMove82), (EN.Certificate.SharedKeys.v07208, maskMove67), (EN.Certificate.SharedKeys.v08801, maskMove68), (EN.Certificate.SharedKeys.v08579, maskMove91), (EN.Certificate.SharedKeys.v09132, maskMove84), (EN.Certificate.SharedKeys.v11980, maskMove71), (EN.Certificate.SharedKeys.v12082, maskMove72), (EN.Certificate.SharedKeys.v09591, maskMove92), (EN.Certificate.SharedKeys.v12580, maskMove86), (EN.Certificate.SharedKeys.v10029, maskMove75), (EN.Certificate.SharedKeys.v12745, maskMove76), (EN.Certificate.SharedKeys.v12825, maskMove93), (EN.Certificate.SharedKeys.v13001, maskMove88), (EN.Certificate.SharedKeys.v13134, maskMove79), (EN.Certificate.SharedKeys.v13360, maskMove80)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-235997) 67108864, #[(⟨5, 185, 3, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 185, 3, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 694, 2, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5873, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 4, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 8, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5948, 8, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5950, 8, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 8, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 4), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-874885) 33554432, #[(⟨5, 185, 3, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 185, 3, 7, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 760, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 8, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1885, 8, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5941, 4, 10, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 5943, 8, 12, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 5948, 8, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5950, 8, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 8, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01946, maskMove64), (EN.Certificate.SharedKeys.v05997, maskMove94), (EN.Certificate.SharedKeys.v12316, maskMove85), (EN.Certificate.SharedKeys.v07291, maskMove73), (EN.Certificate.SharedKeys.v12422, maskMove74), (EN.Certificate.SharedKeys.v09591, maskMove92), (EN.Certificate.SharedKeys.v12580, maskMove86), (EN.Certificate.SharedKeys.v10029, maskMove75), (EN.Certificate.SharedKeys.v12745, maskMove76), (EN.Certificate.SharedKeys.v09591, maskMove95), (EN.Certificate.SharedKeys.v12580, maskMove87), (EN.Certificate.SharedKeys.v10029, maskMove77), (EN.Certificate.SharedKeys.v12745, maskMove78), (EN.Certificate.SharedKeys.v12825, maskMove93), (EN.Certificate.SharedKeys.v13001, maskMove88), (EN.Certificate.SharedKeys.v13134, maskMove79), (EN.Certificate.SharedKeys.v13360, maskMove80)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨663, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-36903) 8388608, #[(⟨6, 663, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 7, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2359, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6831, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39471, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39550, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41953, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42223, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42415, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42487, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42493, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04845, maskMove0), (EN.Certificate.SharedKeys.v16201, maskMove1), (EN.Certificate.SharedKeys.v16771, maskMove2), (EN.Certificate.SharedKeys.v16813, maskMove3), (EN.Certificate.SharedKeys.v18196, maskMove4), (EN.Certificate.SharedKeys.v16813, maskMove5), (EN.Certificate.SharedKeys.v18196, maskMove6), (EN.Certificate.SharedKeys.v21682, maskMove7), (EN.Certificate.SharedKeys.v22023, maskMove8), (EN.Certificate.SharedKeys.v16832, maskMove9), (EN.Certificate.SharedKeys.v21728, maskMove10), (EN.Certificate.SharedKeys.v18339, maskMove11), (EN.Certificate.SharedKeys.v22319, maskMove12), (EN.Certificate.SharedKeys.v18339, maskMove13), (EN.Certificate.SharedKeys.v22319, maskMove14), (EN.Certificate.SharedKeys.v22430, maskMove15), (EN.Certificate.SharedKeys.v24410, maskMove16), (EN.Certificate.SharedKeys.v24138, maskMove96), (EN.Certificate.SharedKeys.v24195, maskMove18), (EN.Certificate.SharedKeys.v24541, maskMove19), (EN.Certificate.SharedKeys.v24854, maskMove20), (EN.Certificate.SharedKeys.v24541, maskMove21), (EN.Certificate.SharedKeys.v24854, maskMove22), (EN.Certificate.SharedKeys.v25123, maskMove23), (EN.Certificate.SharedKeys.v25360, maskMove24), (EN.Certificate.SharedKeys.v24597, maskMove25), (EN.Certificate.SharedKeys.v25236, maskMove26), (EN.Certificate.SharedKeys.v24984, maskMove27), (EN.Certificate.SharedKeys.v25427, maskMove97), (EN.Certificate.SharedKeys.v24984, maskMove29), (EN.Certificate.SharedKeys.v25427, maskMove98), (EN.Certificate.SharedKeys.v25478, maskMove31), (EN.Certificate.SharedKeys.v25584, maskMove32)]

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
  replayPatternAt 4 ⟨663, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-87661) 67108864, #[(⟨6, 663, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 7, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6831, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39533, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 41966, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42223, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42478, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42487, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04844, maskMove0), (EN.Certificate.SharedKeys.v16407, maskMove33), (EN.Certificate.SharedKeys.v16771, maskMove2), (EN.Certificate.SharedKeys.v18051, maskMove34), (EN.Certificate.SharedKeys.v18196, maskMove4), (EN.Certificate.SharedKeys.v18051, maskMove35), (EN.Certificate.SharedKeys.v18196, maskMove6), (EN.Certificate.SharedKeys.v21953, maskMove36), (EN.Certificate.SharedKeys.v22023, maskMove8), (EN.Certificate.SharedKeys.v21702, maskMove37), (EN.Certificate.SharedKeys.v21728, maskMove10), (EN.Certificate.SharedKeys.v22219, maskMove38), (EN.Certificate.SharedKeys.v22319, maskMove12), (EN.Certificate.SharedKeys.v22219, maskMove39), (EN.Certificate.SharedKeys.v22319, maskMove14), (EN.Certificate.SharedKeys.v24362, maskMove40), (EN.Certificate.SharedKeys.v24410, maskMove16), (EN.Certificate.SharedKeys.v22096, maskMove41), (EN.Certificate.SharedKeys.v24195, maskMove18), (EN.Certificate.SharedKeys.v24799, maskMove42), (EN.Certificate.SharedKeys.v24854, maskMove20), (EN.Certificate.SharedKeys.v24799, maskMove43), (EN.Certificate.SharedKeys.v24854, maskMove22), (EN.Certificate.SharedKeys.v25331, maskMove44), (EN.Certificate.SharedKeys.v25360, maskMove24), (EN.Certificate.SharedKeys.v25190, maskMove45), (EN.Certificate.SharedKeys.v25236, maskMove26), (EN.Certificate.SharedKeys.v25391, maskMove99), (EN.Certificate.SharedKeys.v25427, maskMove97), (EN.Certificate.SharedKeys.v25391, maskMove100), (EN.Certificate.SharedKeys.v25427, maskMove98), (EN.Certificate.SharedKeys.v25526, maskMove48), (EN.Certificate.SharedKeys.v25584, maskMove32)]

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
  replayPatternAt 4 ⟨663, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-276939) 33554432, #[(⟨6, 663, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2859, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39471, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04843, maskMove49), (EN.Certificate.SharedKeys.v16718, maskMove50), (EN.Certificate.SharedKeys.v16813, maskMove3), (EN.Certificate.SharedKeys.v18051, maskMove34), (EN.Certificate.SharedKeys.v18196, maskMove4), (EN.Certificate.SharedKeys.v21661, maskMove51), (EN.Certificate.SharedKeys.v21682, maskMove7), (EN.Certificate.SharedKeys.v21953, maskMove36), (EN.Certificate.SharedKeys.v22023, maskMove8), (EN.Certificate.SharedKeys.v18248, maskMove52), (EN.Certificate.SharedKeys.v18339, maskMove11), (EN.Certificate.SharedKeys.v22219, maskMove38), (EN.Certificate.SharedKeys.v22319, maskMove12), (EN.Certificate.SharedKeys.v22352, maskMove53), (EN.Certificate.SharedKeys.v22430, maskMove15), (EN.Certificate.SharedKeys.v24362, maskMove40), (EN.Certificate.SharedKeys.v24410, maskMove16), (EN.Certificate.SharedKeys.v24512, maskMove54), (EN.Certificate.SharedKeys.v24541, maskMove19), (EN.Certificate.SharedKeys.v24799, maskMove42), (EN.Certificate.SharedKeys.v24854, maskMove20), (EN.Certificate.SharedKeys.v25084, maskMove55), (EN.Certificate.SharedKeys.v25123, maskMove23), (EN.Certificate.SharedKeys.v25331, maskMove44), (EN.Certificate.SharedKeys.v25360, maskMove24), (EN.Certificate.SharedKeys.v24929, maskMove56), (EN.Certificate.SharedKeys.v24984, maskMove27), (EN.Certificate.SharedKeys.v25391, maskMove99), (EN.Certificate.SharedKeys.v25427, maskMove97), (EN.Certificate.SharedKeys.v25449, maskMove57), (EN.Certificate.SharedKeys.v25478, maskMove31), (EN.Certificate.SharedKeys.v25526, maskMove48), (EN.Certificate.SharedKeys.v25584, maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex2 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-276939) 33554432, #[(⟨6, 663, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2859, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39471, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨663, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-356993) 67108864, #[(⟨6, 663, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2862, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39541, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39548, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42235, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42486, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42487, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42492, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04842, maskMove0), (EN.Certificate.SharedKeys.v16740, maskMove58), (EN.Certificate.SharedKeys.v16832, maskMove9), (EN.Certificate.SharedKeys.v21702, maskMove37), (EN.Certificate.SharedKeys.v21728, maskMove10), (EN.Certificate.SharedKeys.v18248, maskMove52), (EN.Certificate.SharedKeys.v18339, maskMove11), (EN.Certificate.SharedKeys.v22219, maskMove38), (EN.Certificate.SharedKeys.v22319, maskMove12), (EN.Certificate.SharedKeys.v18248, maskMove59), (EN.Certificate.SharedKeys.v18339, maskMove13), (EN.Certificate.SharedKeys.v22219, maskMove39), (EN.Certificate.SharedKeys.v22319, maskMove14), (EN.Certificate.SharedKeys.v22352, maskMove53), (EN.Certificate.SharedKeys.v22430, maskMove15), (EN.Certificate.SharedKeys.v24362, maskMove40), (EN.Certificate.SharedKeys.v24410, maskMove16), (EN.Certificate.SharedKeys.v24560, maskMove60), (EN.Certificate.SharedKeys.v24597, maskMove25), (EN.Certificate.SharedKeys.v25190, maskMove45), (EN.Certificate.SharedKeys.v25236, maskMove26), (EN.Certificate.SharedKeys.v24929, maskMove56), (EN.Certificate.SharedKeys.v24984, maskMove27), (EN.Certificate.SharedKeys.v25391, maskMove99), (EN.Certificate.SharedKeys.v25427, maskMove97), (EN.Certificate.SharedKeys.v24929, maskMove61), (EN.Certificate.SharedKeys.v24984, maskMove29), (EN.Certificate.SharedKeys.v25391, maskMove100), (EN.Certificate.SharedKeys.v25427, maskMove98), (EN.Certificate.SharedKeys.v25449, maskMove57), (EN.Certificate.SharedKeys.v25478, maskMove31), (EN.Certificate.SharedKeys.v25526, maskMove48), (EN.Certificate.SharedKeys.v25584, maskMove32)]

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

end EN.Certificate.ReplayDegreeRows.Rows04256
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04272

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
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 1050935
  destination := 41953
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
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
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 1
  source := 7
  destination := 7
  witness := ⟨#[1, 0, 2], #[1, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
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
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 3
  source := 863
  destination := 255
  witness := ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩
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
  source := 599
  destination := 221
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 3
  source := 791
  destination := 221
  witness := ⟨#[1, 4, 0, 2, 3], #[2, 0, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 3
  source := 855
  destination := 254
  witness := ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 3
  source := 87
  destination := 59
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 3
  source := 343
  destination := 187
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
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
  source := 873
  destination := 663
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 889
  destination := 761
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 2921
  destination := 923
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 2937
  destination := 1781
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 9065
  destination := 923
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 9081
  destination := 1781
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 11113
  destination := 5873
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 11129
  destination := 5875
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 17257
  destination := 926
  witness := ⟨#[4, 0, 2, 3, 1, 5], #[1, 4, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 17273
  destination := 5911
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 19305
  destination := 1885
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 19321
  destination := 5943
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 25449
  destination := 1885
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 25465
  destination := 5943
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 27497
  destination := 5950
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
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
  source := 633
  destination := 633
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 2681
  destination := 762
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 8825
  destination := 762
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 10873
  destination := 1788
  witness := ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 17017
  destination := 5907
  witness := ⟨#[2, 0, 1, 5, 3, 4], #[1, 2, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 19065
  destination := 5941
  witness := ⟨#[2, 1, 0, 5, 4, 3], #[2, 1, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 25209
  destination := 5941
  witness := ⟨#[2, 1, 5, 0, 4, 3], #[3, 1, 0, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 27257
  destination := 5949
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 3
  source := 185
  destination := 185
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 2665
  destination := 694
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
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
  source := 19049
  destination := 1881
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 27241
  destination := 5948
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 17001
  destination := 760
  witness := ⟨#[4, 1, 2, 3, 0, 5], #[4, 1, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 25193
  destination := 1881
  witness := ⟨#[3, 1, 5, 0, 2, 4], #[3, 1, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 3
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 3
  source := 543
  destination := 207
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨663, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-4103609) 67108864, #[(⟨6, 663, 7, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 7, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39522, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41953, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42103, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42222, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42223, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42414, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42235, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42486, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42487, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42492, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04841, maskMove0), (EN.Certificate.SharedKeys.v21761, maskMove1), (EN.Certificate.SharedKeys.v24138, maskMove2), (EN.Certificate.SharedKeys.v22096, maskMove3), (EN.Certificate.SharedKeys.v24195, maskMove4), (EN.Certificate.SharedKeys.v24512, maskMove5), (EN.Certificate.SharedKeys.v24541, maskMove6), (EN.Certificate.SharedKeys.v24799, maskMove7), (EN.Certificate.SharedKeys.v24854, maskMove8), (EN.Certificate.SharedKeys.v24512, maskMove9), (EN.Certificate.SharedKeys.v24541, maskMove10), (EN.Certificate.SharedKeys.v24799, maskMove11), (EN.Certificate.SharedKeys.v24854, maskMove12), (EN.Certificate.SharedKeys.v25084, maskMove13), (EN.Certificate.SharedKeys.v25123, maskMove14), (EN.Certificate.SharedKeys.v25331, maskMove15), (EN.Certificate.SharedKeys.v25360, maskMove16), (EN.Certificate.SharedKeys.v24560, maskMove17), (EN.Certificate.SharedKeys.v24597, maskMove18), (EN.Certificate.SharedKeys.v25190, maskMove19), (EN.Certificate.SharedKeys.v25236, maskMove20), (EN.Certificate.SharedKeys.v24929, maskMove21), (EN.Certificate.SharedKeys.v24984, maskMove22), (EN.Certificate.SharedKeys.v25391, maskMove23), (EN.Certificate.SharedKeys.v25427, maskMove24), (EN.Certificate.SharedKeys.v24929, maskMove25), (EN.Certificate.SharedKeys.v24984, maskMove26), (EN.Certificate.SharedKeys.v25391, maskMove27), (EN.Certificate.SharedKeys.v25427, maskMove28), (EN.Certificate.SharedKeys.v25449, maskMove29), (EN.Certificate.SharedKeys.v25478, maskMove30), (EN.Certificate.SharedKeys.v25526, maskMove31), (EN.Certificate.SharedKeys.v25584, maskMove32)]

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
  replayPatternAt 1 ⟨7, (0, 1), (0, 1), #[0, 0, 2]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-1834305) 33554432, #[(⟨3, 7, 0, 0, #[0, 0, 2]⟩, 1), (⟨3, 7, 0, 0, #[0, 0, 3]⟩, -1), (⟨4, 15, 3, 3, #[2, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 2, 0, 0]⟩, -2), (⟨4, 63, 0, 0, #[0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00072, maskMove33), (EN.Certificate.SharedKeys.v00466, maskMove34), (EN.Certificate.SharedKeys.v00591, maskMove35), (EN.Certificate.SharedKeys.v00591, maskMove36), (EN.Certificate.SharedKeys.v00679, maskMove37)]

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
  replayPatternAt 1 ⟨7, (0, 1), (0, 1), #[0, 0, 2]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-408923) 33554432, #[(⟨3, 7, 0, 0, #[0, 0, 2]⟩, 1), (⟨3, 7, 0, 0, #[0, 1, 2]⟩, -1), (⟨4, 15, 0, 0, #[0, 0, 2, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 2, 0, 0]⟩, -1), (⟨4, 31, 0, 0, #[0, 0, 0, 2]⟩, -1), (⟨4, 63, 0, 0, #[0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00076, maskMove38), (EN.Certificate.SharedKeys.v00276, maskMove39), (EN.Certificate.SharedKeys.v00526, maskMove40), (EN.Certificate.SharedKeys.v00591, maskMove35), (EN.Certificate.SharedKeys.v00679, maskMove37)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-408923) 33554432, #[(⟨3, 7, 0, 0, #[0, 0, 2]⟩, 1), (⟨3, 7, 0, 0, #[0, 1, 2]⟩, -1), (⟨4, 15, 0, 0, #[0, 0, 2, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 2, 0, 0]⟩, -1), (⟨4, 31, 0, 0, #[0, 0, 0, 2]⟩, -1), (⟨4, 63, 0, 0, #[0, 0, 0, 2]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  replayPatternAt 2 ⟨15, (1, 2), (1, 2), #[1, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-170207) 67108864, #[(⟨4, 15, 3, 3, #[1, 0, 0, 1]⟩, 1), (⟨4, 15, 3, 3, #[2, 0, 0, 1]⟩, -1), (⟨5, 31, 4, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 207, 6, 6, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 63, 4, 4, #[1, 0, 0, 0, 1]⟩, -2), (⟨5, 223, 6, 6, #[1, 0, 0, 1, 0]⟩, -2), (⟨5, 191, 4, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 7, 7, #[0, 1, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00467, maskMove39), (EN.Certificate.SharedKeys.v00994, maskMove41), (EN.Certificate.SharedKeys.v01673, maskMove42), (EN.Certificate.SharedKeys.v01673, maskMove43), (EN.Certificate.SharedKeys.v02400, maskMove44), (EN.Certificate.SharedKeys.v02503, maskMove45), (EN.Certificate.SharedKeys.v03072, maskMove46), (EN.Certificate.SharedKeys.v03072, maskMove47), (EN.Certificate.SharedKeys.v03516, maskMove48)]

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
  replayPatternAt 2 ⟨15, (1, 2), (1, 2), #[1, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-1521391) 33554432, #[(⟨4, 15, 3, 3, #[1, 0, 0, 1]⟩, 1), (⟨4, 15, 3, 3, #[1, 0, 0, 2]⟩, -1), (⟨5, 185, 7, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 207, 6, 6, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 1, 1, 0, 0]⟩, -2), (⟨5, 223, 6, 6, #[1, 0, 0, 1, 0]⟩, -2), (⟨5, 254, 7, 7, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 255, 7, 7, #[0, 1, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00461, maskMove39), (EN.Certificate.SharedKeys.v02026, maskMove49), (EN.Certificate.SharedKeys.v02503, maskMove45), (EN.Certificate.SharedKeys.v02730, maskMove50), (EN.Certificate.SharedKeys.v03072, maskMove46), (EN.Certificate.SharedKeys.v02730, maskMove51), (EN.Certificate.SharedKeys.v03072, maskMove47), (EN.Certificate.SharedKeys.v03270, maskMove52), (EN.Certificate.SharedKeys.v03516, maskMove48)]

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
  replayPatternAt 2 ⟨15, (1, 2), (1, 2), #[1, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (147615) 33554432, #[(⟨4, 15, 3, 3, #[1, 0, 0, 1]⟩, 1), (⟨4, 15, 3, 3, #[1, 0, 1, 1]⟩, -1), (⟨5, 59, 1, 1, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 63, 4, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 3, 3, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 4, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 191, 4, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 7, 7, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 255, 7, 7, #[0, 1, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00463, maskMove53), (EN.Certificate.SharedKeys.v01174, maskMove54), (EN.Certificate.SharedKeys.v01673, maskMove42), (EN.Certificate.SharedKeys.v02214, maskMove55), (EN.Certificate.SharedKeys.v02400, maskMove44), (EN.Certificate.SharedKeys.v02730, maskMove50), (EN.Certificate.SharedKeys.v03072, maskMove46), (EN.Certificate.SharedKeys.v03270, maskMove52), (EN.Certificate.SharedKeys.v03516, maskMove48)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (147615) 33554432, #[(⟨4, 15, 3, 3, #[1, 0, 0, 1]⟩, 1), (⟨4, 15, 3, 3, #[1, 0, 1, 1]⟩, -1), (⟨5, 59, 1, 1, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 63, 4, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 3, 3, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 187, 4, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 191, 4, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 7, 7, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 255, 7, 7, #[0, 1, 0, 0, 1]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨185, (2, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-65117) 16777216, #[(⟨5, 185, 7, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 185, 7, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 663, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1781, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 5873, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 926, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5943, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5950, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02022, maskMove56), (EN.Certificate.SharedKeys.v04851, maskMove57), (EN.Certificate.SharedKeys.v06205, maskMove58), (EN.Certificate.SharedKeys.v07195, maskMove59), (EN.Certificate.SharedKeys.v08906, maskMove60), (EN.Certificate.SharedKeys.v07195, maskMove61), (EN.Certificate.SharedKeys.v08906, maskMove62), (EN.Certificate.SharedKeys.v12011, maskMove63), (EN.Certificate.SharedKeys.v12135, maskMove64), (EN.Certificate.SharedKeys.v07296, maskMove65), (EN.Certificate.SharedKeys.v12411, maskMove66), (EN.Certificate.SharedKeys.v10015, maskMove67), (EN.Certificate.SharedKeys.v12741, maskMove68), (EN.Certificate.SharedKeys.v10015, maskMove69), (EN.Certificate.SharedKeys.v12741, maskMove70), (EN.Certificate.SharedKeys.v13138, maskMove71), (EN.Certificate.SharedKeys.v13386, maskMove72)]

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
  replayPatternAt 3 ⟨185, (2, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-802221) 67108864, #[(⟨5, 185, 7, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 185, 7, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 633, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1781, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1788, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5907, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 5943, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02026, maskMove56), (EN.Certificate.SharedKeys.v04558, maskMove73), (EN.Certificate.SharedKeys.v06205, maskMove58), (EN.Certificate.SharedKeys.v06365, maskMove74), (EN.Certificate.SharedKeys.v08906, maskMove60), (EN.Certificate.SharedKeys.v06365, maskMove75), (EN.Certificate.SharedKeys.v08906, maskMove62), (EN.Certificate.SharedKeys.v09144, maskMove76), (EN.Certificate.SharedKeys.v12135, maskMove64), (EN.Certificate.SharedKeys.v12331, maskMove77), (EN.Certificate.SharedKeys.v12411, maskMove66), (EN.Certificate.SharedKeys.v12571, maskMove78), (EN.Certificate.SharedKeys.v12741, maskMove68), (EN.Certificate.SharedKeys.v12571, maskMove79), (EN.Certificate.SharedKeys.v12741, maskMove70), (EN.Certificate.SharedKeys.v13027, maskMove80), (EN.Certificate.SharedKeys.v13386, maskMove72)]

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
  replayPatternAt 3 ⟨185, (2, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-625171) 67108864, #[(⟨5, 185, 7, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 185, 7, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 694, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5873, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5950, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02021, maskMove81), (EN.Certificate.SharedKeys.v05112, maskMove82), (EN.Certificate.SharedKeys.v06365, maskMove74), (EN.Certificate.SharedKeys.v07195, maskMove59), (EN.Certificate.SharedKeys.v08906, maskMove60), (EN.Certificate.SharedKeys.v08599, maskMove83), (EN.Certificate.SharedKeys.v09144, maskMove76), (EN.Certificate.SharedKeys.v12011, maskMove63), (EN.Certificate.SharedKeys.v12135, maskMove64), (EN.Certificate.SharedKeys.v09579, maskMove84), (EN.Certificate.SharedKeys.v12571, maskMove78), (EN.Certificate.SharedKeys.v10015, maskMove67), (EN.Certificate.SharedKeys.v12741, maskMove68), (EN.Certificate.SharedKeys.v12829, maskMove85), (EN.Certificate.SharedKeys.v13027, maskMove80), (EN.Certificate.SharedKeys.v13138, maskMove71), (EN.Certificate.SharedKeys.v13386, maskMove72)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-625171) 67108864, #[(⟨5, 185, 7, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 185, 7, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 694, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5873, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5950, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨185, (2, 3), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-463555) 33554432, #[(⟨5, 185, 7, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 185, 7, 7, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 760, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1885, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5941, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 5943, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5948, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5950, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02020, maskMove56), (EN.Certificate.SharedKeys.v06067, maskMove86), (EN.Certificate.SharedKeys.v12331, maskMove77), (EN.Certificate.SharedKeys.v07296, maskMove65), (EN.Certificate.SharedKeys.v12411, maskMove66), (EN.Certificate.SharedKeys.v09579, maskMove84), (EN.Certificate.SharedKeys.v12571, maskMove78), (EN.Certificate.SharedKeys.v10015, maskMove67), (EN.Certificate.SharedKeys.v12741, maskMove68), (EN.Certificate.SharedKeys.v09579, maskMove87), (EN.Certificate.SharedKeys.v12571, maskMove79), (EN.Certificate.SharedKeys.v10015, maskMove69), (EN.Certificate.SharedKeys.v12741, maskMove70), (EN.Certificate.SharedKeys.v12829, maskMove85), (EN.Certificate.SharedKeys.v13027, maskMove80), (EN.Certificate.SharedKeys.v13138, maskMove71), (EN.Certificate.SharedKeys.v13386, maskMove72)]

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
  replayPatternAt 2 ⟨15, (1, 2), (1, 2), #[1, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-439271) 16777216, #[(⟨4, 15, 3, 3, #[1, 0, 0, 0]⟩, 1), (⟨4, 15, 3, 3, #[2, 0, 0, 0]⟩, -1), (⟨5, 31, 4, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 63, 4, 4, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 191, 4, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 6, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 255, 7, 7, #[0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00466, maskMove39), (EN.Certificate.SharedKeys.v00993, maskMove88), (EN.Certificate.SharedKeys.v01672, maskMove42), (EN.Certificate.SharedKeys.v01672, maskMove43), (EN.Certificate.SharedKeys.v02399, maskMove44), (EN.Certificate.SharedKeys.v02501, maskMove89), (EN.Certificate.SharedKeys.v03070, maskMove46), (EN.Certificate.SharedKeys.v03070, maskMove47), (EN.Certificate.SharedKeys.v03515, maskMove48)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 2 ⟨15, (1, 2), (1, 2), #[1, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (512163) 67108864, #[(⟨4, 15, 3, 3, #[1, 0, 0, 0]⟩, 1), (⟨4, 15, 3, 3, #[1, 0, 1, 0]⟩, -1), (⟨5, 59, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 4, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 4, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 4, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 7, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 7, 7, #[0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00462, maskMove53), (EN.Certificate.SharedKeys.v01172, maskMove54), (EN.Certificate.SharedKeys.v01672, maskMove42), (EN.Certificate.SharedKeys.v02213, maskMove55), (EN.Certificate.SharedKeys.v02399, maskMove44), (EN.Certificate.SharedKeys.v02727, maskMove50), (EN.Certificate.SharedKeys.v03070, maskMove46), (EN.Certificate.SharedKeys.v03269, maskMove52), (EN.Certificate.SharedKeys.v03515, maskMove48)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (512163) 67108864, #[(⟨4, 15, 3, 3, #[1, 0, 0, 0]⟩, 1), (⟨4, 15, 3, 3, #[1, 0, 1, 0]⟩, -1), (⟨5, 59, 1, 1, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 63, 4, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 4, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 191, 4, 4, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 254, 7, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 7, 7, #[0, 1, 0, 0, 0]⟩, -1)]⟩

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

end EN.Certificate.ReplayDegreeRows.Rows04272
end
