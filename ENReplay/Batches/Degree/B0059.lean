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
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P002
public import ENReplay.Keys.P005
public import ENReplay.Keys.P007
public import ENReplay.Keys.P008
public import ENReplay.Keys.P010
public import ENReplay.Keys.P012
public import ENReplay.Keys.P014
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P022
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P037
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P041
public import EN.Certificate.ReplayMin.Minimum2
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size5Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCompact.Counts2Part000
public import EN.Certificate.ReplayCompact.Counts3Part000
public import EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013
public import ENReplay.Keys.P000
public import ENReplay.Keys.P001
public import ENReplay.Keys.P003
public import ENReplay.Keys.P004
public import ENReplay.Keys.P006
public import EN.Certificate.ReplayCatalogueKeys.Size5Part000
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058
public import ENReplay.Keys.P009
public import ENReplay.Keys.P011
public import ENReplay.Keys.P013
public import ENReplay.Keys.P016
public import ENReplay.Keys.P019
public import EN.Certificate.ReplayCatalogueKeys.Size6Part001
public import EN.Certificate.ReplayCatalogueKeys.Size6Part002
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029
public import ENReplay.Keys.P015

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows03776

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
  source := 17007
  destination := 5873
  witness := ⟨#[1, 2, 3, 4, 0, 5], #[4, 0, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 17023
  destination := 5919
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 4
  source := 17263
  destination := 5950
  witness := ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 4
  source := 17279
  destination := 5951
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 4
  source := 19055
  destination := 5950
  witness := ⟨#[2, 3, 0, 4, 1, 5], #[2, 4, 0, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 19071
  destination := 5951
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 4
  source := 19311
  destination := 6014
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 4
  source := 19327
  destination := 6015
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 4
  source := 25199
  destination := 5950
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 25215
  destination := 5951
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 25455
  destination := 6014
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 25471
  destination := 6015
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 4
  source := 27247
  destination := 6014
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 27263
  destination := 6015
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 4
  source := 27503
  destination := 6142
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 27519
  destination := 6143
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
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
  level := 5
  source := 2303
  destination := 2303
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 3327
  destination := 2559
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 18687
  destination := 2559
  witness := ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 19711
  destination := 6655
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 133375
  destination := 2559
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 134399
  destination := 6655
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 149759
  destination := 6655
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 150783
  destination := 39423
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 526591
  destination := 39487
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 527615
  destination := 39551
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 542975
  destination := 39551
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 543999
  destination := 39679
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 657663
  destination := 39551
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 658687
  destination := 39679
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 674047
  destination := 39679
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 675071
  destination := 39935
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 1050879
  destination := 39487
  witness := ⟨#[0, 2, 3, 4, 6, 1, 5], #[0, 5, 1, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 1051903
  destination := 39551
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 1067263
  destination := 39551
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 1068287
  destination := 39679
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 1181951
  destination := 39551
  witness := ⟨#[0, 3, 4, 2, 6, 5, 1], #[0, 6, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 1182975
  destination := 39679
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 1198335
  destination := 39679
  witness := ⟨#[0, 4, 2, 3, 6, 5, 1], #[0, 6, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1199359
  destination := 39935
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1575167
  destination := 40511
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1576191
  destination := 40575
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1591551
  destination := 40575
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1592575
  destination := 40703
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1706239
  destination := 40575
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1707263
  destination := 40703
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1722623
  destination := 40703
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1723647
  destination := 40959
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 4
  source := 639
  destination := 639
  witness := ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 3295
  destination := 2551
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 19679
  destination := 6647
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 134367
  destination := 6647
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 150751
  destination := 39415
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 527583
  destination := 39550
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 543967
  destination := 39678
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 658655
  destination := 39678
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 675039
  destination := 39934
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1051871
  destination := 39550
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1068255
  destination := 39678
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1182943
  destination := 39678
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1199327
  destination := 39934
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1576159
  destination := 40574
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 1592543
  destination := 40702
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 1707231
  destination := 40702
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 1723615
  destination := 40958
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 133343
  destination := 2551
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 149727
  destination := 6647
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 657631
  destination := 39550
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 674015
  destination := 39678
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1181919
  destination := 39550
  witness := ⟨#[0, 3, 4, 2, 6, 5, 1], #[0, 6, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1198303
  destination := 39678
  witness := ⟨#[0, 4, 2, 3, 6, 5, 1], #[0, 6, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1706207
  destination := 40574
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1722591
  destination := 40702
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 639
  destination := 639
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 526559
  destination := 39471
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 542943
  destination := 39550
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1575135
  destination := 40510
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1591519
  destination := 40574
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 3
  source := 695
  destination := 191
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 3
  source := 703
  destination := 255
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 3
  source := 759
  destination := 255
  witness := ⟨#[2, 0, 3, 1, 4], #[1, 3, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 3
  source := 767
  destination := 511
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 3
  source := 951
  destination := 255
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 3
  source := 959
  destination := 511
  witness := ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 3
  source := 1015
  destination := 511
  witness := ⟨#[3, 0, 1, 2, 4], #[1, 2, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 3
  source := 1023
  destination := 1023
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 3
  source := 255
  destination := 255
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 3
  source := 447
  destination := 255
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 3
  source := 511
  destination := 511
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 3
  source := 247
  destination := 191
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 3
  source := 503
  destination := 255
  witness := ⟨#[2, 0, 1, 3, 4], #[1, 2, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 895
  destination := 767
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 2687
  destination := 767
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 2943
  destination := 1791
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 8831
  destination := 767
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 4
  source := 9087
  destination := 1791
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 4
  source := 10879
  destination := 1791
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 4
  source := 11135
  destination := 5887
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 4
  source := 879
  destination := 759
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 4
  source := 2927
  destination := 1783
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 4
  source := 9071
  destination := 1783
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 4
  source := 11119
  destination := 5879
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 3
  source := 191
  destination := 191
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 4
  source := 2671
  destination := 759
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 4
  source := 10863
  destination := 1783
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨191, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-932779) 67108864, #[(⟨5, 191, 4, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 4, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 5873, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 5951, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 12, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6142, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02400, maskMove0), (EN.Certificate.SharedKeys.v12011, maskMove1), (EN.Certificate.SharedKeys.v12510, maskMove2), (EN.Certificate.SharedKeys.v13059, maskMove3), (EN.Certificate.SharedKeys.v13369, maskMove4), (EN.Certificate.SharedKeys.v13059, maskMove5), (EN.Certificate.SharedKeys.v13369, maskMove6), (EN.Certificate.SharedKeys.v14030, maskMove7), (EN.Certificate.SharedKeys.v14306, maskMove8), (EN.Certificate.SharedKeys.v13138, maskMove9), (EN.Certificate.SharedKeys.v13388, maskMove10), (EN.Certificate.SharedKeys.v14044, maskMove11), (EN.Certificate.SharedKeys.v14320, maskMove12), (EN.Certificate.SharedKeys.v14044, maskMove13), (EN.Certificate.SharedKeys.v14320, maskMove14), (EN.Certificate.SharedKeys.v14393, maskMove15), (EN.Certificate.SharedKeys.v14485, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨639, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-684529) 67108864, #[(⟨6, 639, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2303, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6655, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39423, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39679, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39935, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40511, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40703, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40959, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04688, maskMove17), (EN.Certificate.SharedKeys.v16174, maskMove18), (EN.Certificate.SharedKeys.v16666, maskMove19), (EN.Certificate.SharedKeys.v16666, maskMove20), (EN.Certificate.SharedKeys.v17912, maskMove21), (EN.Certificate.SharedKeys.v16672, maskMove22), (EN.Certificate.SharedKeys.v17914, maskMove23), (EN.Certificate.SharedKeys.v17914, maskMove24), (EN.Certificate.SharedKeys.v21618, maskMove25), (EN.Certificate.SharedKeys.v21750, maskMove26), (EN.Certificate.SharedKeys.v22479, maskMove27), (EN.Certificate.SharedKeys.v22479, maskMove28), (EN.Certificate.SharedKeys.v23165, maskMove29), (EN.Certificate.SharedKeys.v22482, maskMove30), (EN.Certificate.SharedKeys.v23167, maskMove31), (EN.Certificate.SharedKeys.v23167, maskMove32), (EN.Certificate.SharedKeys.v23480, maskMove33), (EN.Certificate.SharedKeys.v21750, maskMove34), (EN.Certificate.SharedKeys.v22479, maskMove35), (EN.Certificate.SharedKeys.v22479, maskMove36), (EN.Certificate.SharedKeys.v23165, maskMove37), (EN.Certificate.SharedKeys.v22482, maskMove38), (EN.Certificate.SharedKeys.v23167, maskMove39), (EN.Certificate.SharedKeys.v23167, maskMove40), (EN.Certificate.SharedKeys.v23480, maskMove41), (EN.Certificate.SharedKeys.v23609, maskMove42), (EN.Certificate.SharedKeys.v23909, maskMove43), (EN.Certificate.SharedKeys.v23909, maskMove44), (EN.Certificate.SharedKeys.v24094, maskMove45), (EN.Certificate.SharedKeys.v23912, maskMove46), (EN.Certificate.SharedKeys.v24096, maskMove47), (EN.Certificate.SharedKeys.v24096, maskMove48), (EN.Certificate.SharedKeys.v24130, maskMove49)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨639, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-472547) 67108864, #[(⟨6, 639, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2551, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39423, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39934, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39935, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40574, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40958, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04687, maskMove50), (EN.Certificate.SharedKeys.v16503, maskMove51), (EN.Certificate.SharedKeys.v16666, maskMove19), (EN.Certificate.SharedKeys.v17842, maskMove52), (EN.Certificate.SharedKeys.v17912, maskMove21), (EN.Certificate.SharedKeys.v17845, maskMove53), (EN.Certificate.SharedKeys.v17914, maskMove23), (EN.Certificate.SharedKeys.v21604, maskMove54), (EN.Certificate.SharedKeys.v21618, maskMove25), (EN.Certificate.SharedKeys.v22431, maskMove55), (EN.Certificate.SharedKeys.v22479, maskMove27), (EN.Certificate.SharedKeys.v23114, maskMove56), (EN.Certificate.SharedKeys.v23165, maskMove29), (EN.Certificate.SharedKeys.v23116, maskMove57), (EN.Certificate.SharedKeys.v23167, maskMove31), (EN.Certificate.SharedKeys.v23446, maskMove58), (EN.Certificate.SharedKeys.v23480, maskMove33), (EN.Certificate.SharedKeys.v22431, maskMove59), (EN.Certificate.SharedKeys.v22479, maskMove35), (EN.Certificate.SharedKeys.v23114, maskMove60), (EN.Certificate.SharedKeys.v23165, maskMove37), (EN.Certificate.SharedKeys.v23116, maskMove61), (EN.Certificate.SharedKeys.v23167, maskMove39), (EN.Certificate.SharedKeys.v23446, maskMove62), (EN.Certificate.SharedKeys.v23480, maskMove41), (EN.Certificate.SharedKeys.v23867, maskMove63), (EN.Certificate.SharedKeys.v23909, maskMove43), (EN.Certificate.SharedKeys.v24049, maskMove64), (EN.Certificate.SharedKeys.v24094, maskMove45), (EN.Certificate.SharedKeys.v24051, maskMove65), (EN.Certificate.SharedKeys.v24096, maskMove47), (EN.Certificate.SharedKeys.v24111, maskMove66), (EN.Certificate.SharedKeys.v24130, maskMove49)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex1 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-472547) 67108864, #[(⟨6, 639, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2551, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39423, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39934, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39935, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40574, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40958, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨639, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-731855) 67108864, #[(⟨6, 639, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2551, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6655, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39415, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39423, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39679, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39934, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39935, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40574, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40703, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40958, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04686, maskMove17), (EN.Certificate.SharedKeys.v16509, maskMove67), (EN.Certificate.SharedKeys.v16672, maskMove22), (EN.Certificate.SharedKeys.v17845, maskMove53), (EN.Certificate.SharedKeys.v17914, maskMove23), (EN.Certificate.SharedKeys.v17845, maskMove68), (EN.Certificate.SharedKeys.v17914, maskMove24), (EN.Certificate.SharedKeys.v21604, maskMove54), (EN.Certificate.SharedKeys.v21618, maskMove25), (EN.Certificate.SharedKeys.v22434, maskMove69), (EN.Certificate.SharedKeys.v22482, maskMove30), (EN.Certificate.SharedKeys.v23116, maskMove57), (EN.Certificate.SharedKeys.v23167, maskMove31), (EN.Certificate.SharedKeys.v23116, maskMove70), (EN.Certificate.SharedKeys.v23167, maskMove32), (EN.Certificate.SharedKeys.v23446, maskMove58), (EN.Certificate.SharedKeys.v23480, maskMove33), (EN.Certificate.SharedKeys.v22434, maskMove71), (EN.Certificate.SharedKeys.v22482, maskMove38), (EN.Certificate.SharedKeys.v23116, maskMove61), (EN.Certificate.SharedKeys.v23167, maskMove39), (EN.Certificate.SharedKeys.v23116, maskMove72), (EN.Certificate.SharedKeys.v23167, maskMove40), (EN.Certificate.SharedKeys.v23446, maskMove62), (EN.Certificate.SharedKeys.v23480, maskMove41), (EN.Certificate.SharedKeys.v23870, maskMove73), (EN.Certificate.SharedKeys.v23912, maskMove46), (EN.Certificate.SharedKeys.v24051, maskMove65), (EN.Certificate.SharedKeys.v24096, maskMove47), (EN.Certificate.SharedKeys.v24051, maskMove74), (EN.Certificate.SharedKeys.v24096, maskMove48), (EN.Certificate.SharedKeys.v24111, maskMove66), (EN.Certificate.SharedKeys.v24130, maskMove49)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex3 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨639, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (32383) 8388608, #[(⟨6, 639, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39471, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39934, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40511, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40575, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40702, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40703, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40958, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04685, maskMove75), (EN.Certificate.SharedKeys.v21683, maskMove76), (EN.Certificate.SharedKeys.v21750, maskMove26), (EN.Certificate.SharedKeys.v22431, maskMove55), (EN.Certificate.SharedKeys.v22479, maskMove27), (EN.Certificate.SharedKeys.v22431, maskMove77), (EN.Certificate.SharedKeys.v22479, maskMove28), (EN.Certificate.SharedKeys.v23114, maskMove56), (EN.Certificate.SharedKeys.v23165, maskMove29), (EN.Certificate.SharedKeys.v22434, maskMove69), (EN.Certificate.SharedKeys.v22482, maskMove30), (EN.Certificate.SharedKeys.v23116, maskMove57), (EN.Certificate.SharedKeys.v23167, maskMove31), (EN.Certificate.SharedKeys.v23116, maskMove70), (EN.Certificate.SharedKeys.v23167, maskMove32), (EN.Certificate.SharedKeys.v23446, maskMove58), (EN.Certificate.SharedKeys.v23480, maskMove33), (EN.Certificate.SharedKeys.v23588, maskMove78), (EN.Certificate.SharedKeys.v23609, maskMove42), (EN.Certificate.SharedKeys.v23867, maskMove63), (EN.Certificate.SharedKeys.v23909, maskMove43), (EN.Certificate.SharedKeys.v23867, maskMove79), (EN.Certificate.SharedKeys.v23909, maskMove44), (EN.Certificate.SharedKeys.v24049, maskMove64), (EN.Certificate.SharedKeys.v24094, maskMove45), (EN.Certificate.SharedKeys.v23870, maskMove73), (EN.Certificate.SharedKeys.v23912, maskMove46), (EN.Certificate.SharedKeys.v24051, maskMove65), (EN.Certificate.SharedKeys.v24096, maskMove47), (EN.Certificate.SharedKeys.v24051, maskMove74), (EN.Certificate.SharedKeys.v24096, maskMove48), (EN.Certificate.SharedKeys.v24111, maskMove66), (EN.Certificate.SharedKeys.v24130, maskMove49)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex4 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (32383) 8388608, #[(⟨6, 639, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39471, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39934, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40511, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40575, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40702, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40703, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40958, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  replayPatternAt 2 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-1026403) 16777216, #[(⟨4, 63, 0, 1, #[0, 0, 0, 2]⟩, 1), (⟨4, 63, 0, 1, #[0, 0, 0, 3]⟩, -1), (⟨5, 191, 4, 5, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 2, 0, 0, 0]⟩, -2), (⟨5, 511, 0, 2, #[0, 0, 2, 0, 0]⟩, -2), (⟨5, 511, 2, 5, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 1023, 0, 1, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00696, maskMove80), (EN.Certificate.SharedKeys.v02419, maskMove81), (EN.Certificate.SharedKeys.v03366, maskMove82), (EN.Certificate.SharedKeys.v03457, maskMove83), (EN.Certificate.SharedKeys.v03674, maskMove84), (EN.Certificate.SharedKeys.v03457, maskMove85), (EN.Certificate.SharedKeys.v03674, maskMove86), (EN.Certificate.SharedKeys.v03739, maskMove87), (EN.Certificate.SharedKeys.v03769, maskMove88)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex3 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 2 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-69321) 8388608, #[(⟨4, 63, 0, 1, #[0, 0, 0, 2]⟩, 1), (⟨4, 63, 0, 1, #[1, 0, 0, 2]⟩, -1), (⟨5, 191, 0, 1, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 255, 1, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[0, 0, 0, 2, 0]⟩, -2), (⟨5, 511, 0, 2, #[0, 0, 2, 0, 0]⟩, -2), (⟨5, 511, 0, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 1023, 0, 1, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00708, maskMove80), (EN.Certificate.SharedKeys.v02297, maskMove0), (EN.Certificate.SharedKeys.v03291, maskMove89), (EN.Certificate.SharedKeys.v03291, maskMove90), (EN.Certificate.SharedKeys.v03655, maskMove91), (EN.Certificate.SharedKeys.v03366, maskMove82), (EN.Certificate.SharedKeys.v03674, maskMove84), (EN.Certificate.SharedKeys.v03674, maskMove86), (EN.Certificate.SharedKeys.v03769, maskMove88)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 2 ⟨63, (0, 1), (0, 2), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-831011) 67108864, #[(⟨4, 63, 0, 1, #[0, 0, 0, 2]⟩, 1), (⟨4, 63, 0, 1, #[0, 0, 1, 2]⟩, -1), (⟨5, 191, 0, 4, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 255, 1, 4, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 511, 2, 5, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 511, 0, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 1023, 0, 1, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00699, maskMove92), (EN.Certificate.SharedKeys.v02329, maskMove93), (EN.Certificate.SharedKeys.v03291, maskMove89), (EN.Certificate.SharedKeys.v03398, maskMove94), (EN.Certificate.SharedKeys.v03655, maskMove91), (EN.Certificate.SharedKeys.v03457, maskMove83), (EN.Certificate.SharedKeys.v03674, maskMove84), (EN.Certificate.SharedKeys.v03739, maskMove87), (EN.Certificate.SharedKeys.v03769, maskMove88)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-831011) 67108864, #[(⟨4, 63, 0, 1, #[0, 0, 0, 2]⟩, 1), (⟨4, 63, 0, 1, #[0, 0, 1, 2]⟩, -1), (⟨5, 191, 0, 4, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 255, 1, 4, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 511, 2, 5, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 511, 0, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 1023, 0, 1, #[0, 0, 0, 0, 2]⟩, -1)]⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨191, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-486541) 16777216, #[(⟨5, 191, 4, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 4, 5, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1791, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1791, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 12, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 10, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02419, maskMove0), (EN.Certificate.SharedKeys.v04693, maskMove17), (EN.Certificate.SharedKeys.v06978, maskMove95), (EN.Certificate.SharedKeys.v06992, maskMove96), (EN.Certificate.SharedKeys.v09467, maskMove97), (EN.Certificate.SharedKeys.v06992, maskMove98), (EN.Certificate.SharedKeys.v09467, maskMove99), (EN.Certificate.SharedKeys.v09486, maskMove100), (EN.Certificate.SharedKeys.v12281, maskMove101), (EN.Certificate.SharedKeys.v12515, maskMove2), (EN.Certificate.SharedKeys.v13375, maskMove4), (EN.Certificate.SharedKeys.v13382, maskMove6), (EN.Certificate.SharedKeys.v14313, maskMove8), (EN.Certificate.SharedKeys.v13382, maskMove10), (EN.Certificate.SharedKeys.v14313, maskMove12), (EN.Certificate.SharedKeys.v14326, maskMove14), (EN.Certificate.SharedKeys.v14490, maskMove16)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨191, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-38753) 33554432, #[(⟨5, 191, 4, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 4, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 759, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1791, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5879, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6142, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02418, maskMove0), (EN.Certificate.SharedKeys.v05916, maskMove102), (EN.Certificate.SharedKeys.v06978, maskMove95), (EN.Certificate.SharedKeys.v09040, maskMove103), (EN.Certificate.SharedKeys.v09467, maskMove97), (EN.Certificate.SharedKeys.v09040, maskMove104), (EN.Certificate.SharedKeys.v09467, maskMove99), (EN.Certificate.SharedKeys.v12209, maskMove105), (EN.Certificate.SharedKeys.v12281, maskMove101), (EN.Certificate.SharedKeys.v13065, maskMove3), (EN.Certificate.SharedKeys.v13375, maskMove4), (EN.Certificate.SharedKeys.v14037, maskMove7), (EN.Certificate.SharedKeys.v14313, maskMove8), (EN.Certificate.SharedKeys.v14037, maskMove11), (EN.Certificate.SharedKeys.v14313, maskMove12), (EN.Certificate.SharedKeys.v14398, maskMove15), (EN.Certificate.SharedKeys.v14490, maskMove16)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨191, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-296719) 33554432, #[(⟨5, 191, 4, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 4, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 759, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 10, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02417, maskMove106), (EN.Certificate.SharedKeys.v05946, maskMove107), (EN.Certificate.SharedKeys.v06992, maskMove96), (EN.Certificate.SharedKeys.v09040, maskMove103), (EN.Certificate.SharedKeys.v09467, maskMove97), (EN.Certificate.SharedKeys.v09067, maskMove108), (EN.Certificate.SharedKeys.v09486, maskMove100), (EN.Certificate.SharedKeys.v12209, maskMove105), (EN.Certificate.SharedKeys.v12281, maskMove101), (EN.Certificate.SharedKeys.v13102, maskMove5), (EN.Certificate.SharedKeys.v13382, maskMove6), (EN.Certificate.SharedKeys.v14037, maskMove7), (EN.Certificate.SharedKeys.v14313, maskMove8), (EN.Certificate.SharedKeys.v14050, maskMove13), (EN.Certificate.SharedKeys.v14326, maskMove14), (EN.Certificate.SharedKeys.v14398, maskMove15), (EN.Certificate.SharedKeys.v14490, maskMove16)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-296719) 33554432, #[(⟨5, 191, 4, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 4, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 759, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 10, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨191, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-767149) 33554432, #[(⟨5, 191, 4, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 4, 5, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 5873, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 12, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 5951, 9, 12, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 10, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02416, maskMove0), (EN.Certificate.SharedKeys.v12017, maskMove1), (EN.Certificate.SharedKeys.v12515, maskMove2), (EN.Certificate.SharedKeys.v13065, maskMove3), (EN.Certificate.SharedKeys.v13375, maskMove4), (EN.Certificate.SharedKeys.v13102, maskMove5), (EN.Certificate.SharedKeys.v13382, maskMove6), (EN.Certificate.SharedKeys.v14037, maskMove7), (EN.Certificate.SharedKeys.v14313, maskMove8), (EN.Certificate.SharedKeys.v13102, maskMove9), (EN.Certificate.SharedKeys.v13382, maskMove10), (EN.Certificate.SharedKeys.v14037, maskMove11), (EN.Certificate.SharedKeys.v14313, maskMove12), (EN.Certificate.SharedKeys.v14050, maskMove13), (EN.Certificate.SharedKeys.v14326, maskMove14), (EN.Certificate.SharedKeys.v14398, maskMove15), (EN.Certificate.SharedKeys.v14490, maskMove16)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03776
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03792

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 4
  source := 639
  destination := 639
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 5
  source := 2303
  destination := 2303
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 3327
  destination := 2559
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 18687
  destination := 2559
  witness := ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 19711
  destination := 6655
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 133375
  destination := 2559
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 134399
  destination := 6655
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 149759
  destination := 6655
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 150783
  destination := 39423
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 526591
  destination := 39487
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 527615
  destination := 39551
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 542975
  destination := 39551
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 543999
  destination := 39679
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 657663
  destination := 39551
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 658687
  destination := 39679
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 674047
  destination := 39679
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 675071
  destination := 39935
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1050879
  destination := 39487
  witness := ⟨#[0, 2, 3, 4, 6, 1, 5], #[0, 5, 1, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1051903
  destination := 39551
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1067263
  destination := 39551
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1068287
  destination := 39679
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1181951
  destination := 39551
  witness := ⟨#[0, 3, 4, 2, 6, 5, 1], #[0, 6, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1182975
  destination := 39679
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1198335
  destination := 39679
  witness := ⟨#[0, 4, 2, 3, 6, 5, 1], #[0, 6, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1199359
  destination := 39935
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1575167
  destination := 40511
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1576191
  destination := 40575
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1591551
  destination := 40575
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1592575
  destination := 40703
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1706239
  destination := 40575
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1707263
  destination := 40703
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1722623
  destination := 40703
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1723647
  destination := 40959
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 3295
  destination := 2551
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 19679
  destination := 6647
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 134367
  destination := 6647
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 150751
  destination := 39415
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 527583
  destination := 39550
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 543967
  destination := 39678
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 658655
  destination := 39678
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 675039
  destination := 39934
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1051871
  destination := 39550
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1068255
  destination := 39678
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1182943
  destination := 39678
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1199327
  destination := 39934
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1576159
  destination := 40574
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1592543
  destination := 40702
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1707231
  destination := 40702
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1723615
  destination := 40958
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 4
  source := 639
  destination := 639
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 18655
  destination := 2551
  witness := ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 149727
  destination := 6647
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 542943
  destination := 39550
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 674015
  destination := 39678
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1067231
  destination := 39550
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1198303
  destination := 39678
  witness := ⟨#[0, 4, 2, 3, 6, 5, 1], #[0, 6, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1591519
  destination := 40574
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1722591
  destination := 40702
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 639
  destination := 639
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 526559
  destination := 39471
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 657631
  destination := 39550
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1575135
  destination := 40510
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1706207
  destination := 40574
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 0
  source := 1
  destination := 1
  witness := ⟨#[0, 1], #[0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 1
  source := 5
  destination := 3
  witness := ⟨#[1, 0, 2], #[1, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 1
  source := 7
  destination := 7
  witness := ⟨#[0, 1, 2], #[0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 1
  source := 3
  destination := 3
  witness := ⟨#[0, 1, 2], #[0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 2
  source := 7
  destination := 7
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 2
  source := 23
  destination := 15
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 2
  source := 39
  destination := 15
  witness := ⟨#[0, 3, 2, 1], #[0, 3, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 2
  source := 55
  destination := 31
  witness := ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 2
  source := 19
  destination := 13
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 2
  source := 51
  destination := 30
  witness := ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 2
  source := 35
  destination := 13
  witness := ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 2
  source := 13
  destination := 13
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 3
  source := 29
  destination := 29
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 3
  source := 93
  destination := 59
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 3
  source := 285
  destination := 62
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 3
  source := 349
  destination := 187
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 3
  source := 541
  destination := 185
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 3
  source := 605
  destination := 187
  witness := ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 3
  source := 797
  destination := 221
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 3
  source := 861
  destination := 223
  witness := ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 3
  source := 533
  destination := 58
  witness := ⟨#[2, 1, 3, 0, 4], #[3, 1, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 3
  source := 597
  destination := 62
  witness := ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 3
  source := 789
  destination := 220
  witness := ⟨#[3, 2, 1, 0, 4], #[3, 2, 1, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 3
  source := 853
  destination := 221
  witness := ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 3
  source := 85
  destination := 29
  witness := ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 3
  source := 341
  destination := 185
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 3
  source := 277
  destination := 58
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨639, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-1707271) 67108864, #[(⟨6, 639, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2303, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6655, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6655, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39423, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39679, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39679, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39935, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40511, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40703, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40703, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04693, maskMove0), (EN.Certificate.SharedKeys.v16175, maskMove1), (EN.Certificate.SharedKeys.v16667, maskMove2), (EN.Certificate.SharedKeys.v16669, maskMove3), (EN.Certificate.SharedKeys.v17913, maskMove4), (EN.Certificate.SharedKeys.v16669, maskMove5), (EN.Certificate.SharedKeys.v17913, maskMove6), (EN.Certificate.SharedKeys.v17916, maskMove7), (EN.Certificate.SharedKeys.v21619, maskMove8), (EN.Certificate.SharedKeys.v21751, maskMove9), (EN.Certificate.SharedKeys.v22480, maskMove10), (EN.Certificate.SharedKeys.v22481, maskMove11), (EN.Certificate.SharedKeys.v23166, maskMove12), (EN.Certificate.SharedKeys.v22481, maskMove13), (EN.Certificate.SharedKeys.v23166, maskMove14), (EN.Certificate.SharedKeys.v23168, maskMove15), (EN.Certificate.SharedKeys.v23481, maskMove16), (EN.Certificate.SharedKeys.v21751, maskMove17), (EN.Certificate.SharedKeys.v22480, maskMove18), (EN.Certificate.SharedKeys.v22481, maskMove19), (EN.Certificate.SharedKeys.v23166, maskMove20), (EN.Certificate.SharedKeys.v22481, maskMove21), (EN.Certificate.SharedKeys.v23166, maskMove22), (EN.Certificate.SharedKeys.v23168, maskMove23), (EN.Certificate.SharedKeys.v23481, maskMove24), (EN.Certificate.SharedKeys.v23610, maskMove25), (EN.Certificate.SharedKeys.v23910, maskMove26), (EN.Certificate.SharedKeys.v23911, maskMove27), (EN.Certificate.SharedKeys.v24095, maskMove28), (EN.Certificate.SharedKeys.v23911, maskMove29), (EN.Certificate.SharedKeys.v24095, maskMove30), (EN.Certificate.SharedKeys.v24097, maskMove31), (EN.Certificate.SharedKeys.v24131, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨639, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (14599) 4194304, #[(⟨6, 639, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6655, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39415, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39423, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39679, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39934, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39935, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40574, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40703, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40958, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04692, maskMove0), (EN.Certificate.SharedKeys.v16504, maskMove33), (EN.Certificate.SharedKeys.v16667, maskMove2), (EN.Certificate.SharedKeys.v17843, maskMove34), (EN.Certificate.SharedKeys.v17913, maskMove4), (EN.Certificate.SharedKeys.v17843, maskMove35), (EN.Certificate.SharedKeys.v17913, maskMove6), (EN.Certificate.SharedKeys.v21605, maskMove36), (EN.Certificate.SharedKeys.v21619, maskMove8), (EN.Certificate.SharedKeys.v22432, maskMove37), (EN.Certificate.SharedKeys.v22480, maskMove10), (EN.Certificate.SharedKeys.v23115, maskMove38), (EN.Certificate.SharedKeys.v23166, maskMove12), (EN.Certificate.SharedKeys.v23115, maskMove39), (EN.Certificate.SharedKeys.v23166, maskMove14), (EN.Certificate.SharedKeys.v23447, maskMove40), (EN.Certificate.SharedKeys.v23481, maskMove16), (EN.Certificate.SharedKeys.v22432, maskMove41), (EN.Certificate.SharedKeys.v22480, maskMove18), (EN.Certificate.SharedKeys.v23115, maskMove42), (EN.Certificate.SharedKeys.v23166, maskMove20), (EN.Certificate.SharedKeys.v23115, maskMove43), (EN.Certificate.SharedKeys.v23166, maskMove22), (EN.Certificate.SharedKeys.v23447, maskMove44), (EN.Certificate.SharedKeys.v23481, maskMove24), (EN.Certificate.SharedKeys.v23868, maskMove45), (EN.Certificate.SharedKeys.v23910, maskMove26), (EN.Certificate.SharedKeys.v24050, maskMove46), (EN.Certificate.SharedKeys.v24095, maskMove28), (EN.Certificate.SharedKeys.v24050, maskMove47), (EN.Certificate.SharedKeys.v24095, maskMove30), (EN.Certificate.SharedKeys.v24112, maskMove48), (EN.Certificate.SharedKeys.v24131, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex1 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨639, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-39923) 67108864, #[(⟨6, 639, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2551, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39423, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39934, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39935, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40574, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40958, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04691, maskMove49), (EN.Certificate.SharedKeys.v16506, maskMove50), (EN.Certificate.SharedKeys.v16669, maskMove3), (EN.Certificate.SharedKeys.v17843, maskMove34), (EN.Certificate.SharedKeys.v17913, maskMove4), (EN.Certificate.SharedKeys.v17847, maskMove51), (EN.Certificate.SharedKeys.v17916, maskMove7), (EN.Certificate.SharedKeys.v21605, maskMove36), (EN.Certificate.SharedKeys.v21619, maskMove8), (EN.Certificate.SharedKeys.v22433, maskMove52), (EN.Certificate.SharedKeys.v22481, maskMove11), (EN.Certificate.SharedKeys.v23115, maskMove38), (EN.Certificate.SharedKeys.v23166, maskMove12), (EN.Certificate.SharedKeys.v23117, maskMove53), (EN.Certificate.SharedKeys.v23168, maskMove15), (EN.Certificate.SharedKeys.v23447, maskMove40), (EN.Certificate.SharedKeys.v23481, maskMove16), (EN.Certificate.SharedKeys.v22433, maskMove54), (EN.Certificate.SharedKeys.v22481, maskMove19), (EN.Certificate.SharedKeys.v23115, maskMove42), (EN.Certificate.SharedKeys.v23166, maskMove20), (EN.Certificate.SharedKeys.v23117, maskMove55), (EN.Certificate.SharedKeys.v23168, maskMove23), (EN.Certificate.SharedKeys.v23447, maskMove44), (EN.Certificate.SharedKeys.v23481, maskMove24), (EN.Certificate.SharedKeys.v23869, maskMove56), (EN.Certificate.SharedKeys.v23911, maskMove27), (EN.Certificate.SharedKeys.v24050, maskMove46), (EN.Certificate.SharedKeys.v24095, maskMove28), (EN.Certificate.SharedKeys.v24052, maskMove57), (EN.Certificate.SharedKeys.v24097, maskMove31), (EN.Certificate.SharedKeys.v24112, maskMove48), (EN.Certificate.SharedKeys.v24131, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex2 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-39923) 67108864, #[(⟨6, 639, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2551, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39423, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39934, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39935, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40574, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40958, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨639, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-459045) 67108864, #[(⟨6, 639, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39471, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40511, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40575, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40702, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40703, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40702, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40958, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04690, maskMove58), (EN.Certificate.SharedKeys.v21684, maskMove59), (EN.Certificate.SharedKeys.v21751, maskMove9), (EN.Certificate.SharedKeys.v22432, maskMove37), (EN.Certificate.SharedKeys.v22480, maskMove10), (EN.Certificate.SharedKeys.v22433, maskMove52), (EN.Certificate.SharedKeys.v22481, maskMove11), (EN.Certificate.SharedKeys.v23115, maskMove38), (EN.Certificate.SharedKeys.v23166, maskMove12), (EN.Certificate.SharedKeys.v22433, maskMove60), (EN.Certificate.SharedKeys.v22481, maskMove13), (EN.Certificate.SharedKeys.v23115, maskMove39), (EN.Certificate.SharedKeys.v23166, maskMove14), (EN.Certificate.SharedKeys.v23117, maskMove53), (EN.Certificate.SharedKeys.v23168, maskMove15), (EN.Certificate.SharedKeys.v23447, maskMove40), (EN.Certificate.SharedKeys.v23481, maskMove16), (EN.Certificate.SharedKeys.v23589, maskMove61), (EN.Certificate.SharedKeys.v23610, maskMove25), (EN.Certificate.SharedKeys.v23868, maskMove45), (EN.Certificate.SharedKeys.v23910, maskMove26), (EN.Certificate.SharedKeys.v23869, maskMove56), (EN.Certificate.SharedKeys.v23911, maskMove27), (EN.Certificate.SharedKeys.v24050, maskMove46), (EN.Certificate.SharedKeys.v24095, maskMove28), (EN.Certificate.SharedKeys.v23869, maskMove62), (EN.Certificate.SharedKeys.v23911, maskMove29), (EN.Certificate.SharedKeys.v24050, maskMove47), (EN.Certificate.SharedKeys.v24095, maskMove30), (EN.Certificate.SharedKeys.v24052, maskMove57), (EN.Certificate.SharedKeys.v24097, maskMove31), (EN.Certificate.SharedKeys.v24112, maskMove48), (EN.Certificate.SharedKeys.v24131, maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex4 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-459045) 67108864, #[(⟨6, 639, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39471, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40511, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40575, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40702, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40703, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40702, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40958, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  replayPatternAt 0 ⟨1, (0, 1), (0, 1), #[1, 2]⟩
    (ReplayMin.Minimum2.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-2727333) 33554432, #[(⟨2, 1, 0, 0, #[1, 2]⟩, 1), (⟨2, 1, 0, 0, #[1, 3]⟩, -1), (⟨3, 3, 0, 0, #[2, 1, 0]⟩, -1), (⟨3, 7, 0, 0, #[1, 2, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00008, maskMove63), (EN.Certificate.SharedKeys.v00040, maskMove64), (EN.Certificate.SharedKeys.v00087, maskMove65)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex1 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 0 ⟨1, (0, 1), (0, 1), #[1, 2]⟩
    (ReplayMin.Minimum2.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-3272373) 33554432, #[(⟨2, 1, 0, 0, #[1, 2]⟩, 1), (⟨2, 1, 0, 0, #[2, 2]⟩, -1), (⟨3, 3, 0, 0, #[1, 2, 0]⟩, -1), (⟨3, 7, 0, 0, #[1, 2, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00010, maskMove63), (EN.Certificate.SharedKeys.v00034, maskMove66), (EN.Certificate.SharedKeys.v00087, maskMove65)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[1, 1, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-6768003) 67108864, #[(⟨3, 3, 0, 0, #[1, 1, 1]⟩, 1), (⟨3, 3, 0, 0, #[2, 1, 1]⟩, -1), (⟨4, 7, 0, 0, #[1, 1, 0, 1]⟩, -1), (⟨4, 15, 0, 0, #[1, 1, 0, 1]⟩, -1), (⟨4, 15, 2, 2, #[1, 0, 1, 1]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00041, maskMove66), (EN.Certificate.SharedKeys.v00131, maskMove67), (EN.Certificate.SharedKeys.v00296, maskMove68), (EN.Certificate.SharedKeys.v00415, maskMove69), (EN.Certificate.SharedKeys.v00599, maskMove70)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[1, 1, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-2320363) 33554432, #[(⟨3, 3, 0, 0, #[1, 1, 1]⟩, 1), (⟨3, 3, 0, 0, #[1, 2, 1]⟩, -1), (⟨4, 13, 0, 0, #[1, 1, 0, 1]⟩, -1), (⟨4, 15, 0, 0, #[1, 1, 0, 1]⟩, -1), (⟨4, 30, 1, 1, #[1, 0, 1, 1]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00035, maskMove66), (EN.Certificate.SharedKeys.v00178, maskMove71), (EN.Certificate.SharedKeys.v00296, maskMove68), (EN.Certificate.SharedKeys.v00487, maskMove72), (EN.Certificate.SharedKeys.v00599, maskMove70)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[1, 1, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-936133) 16777216, #[(⟨3, 3, 0, 0, #[1, 1, 1]⟩, 1), (⟨3, 3, 0, 0, #[1, 1, 2]⟩, -1), (⟨4, 13, 2, 2, #[1, 1, 0, 1]⟩, -1), (⟨4, 15, 2, 2, #[1, 0, 1, 1]⟩, -1), (⟨4, 30, 1, 1, #[1, 0, 1, 1]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00033, maskMove66), (EN.Certificate.SharedKeys.v00242, maskMove73), (EN.Certificate.SharedKeys.v00415, maskMove69), (EN.Certificate.SharedKeys.v00487, maskMove72), (EN.Certificate.SharedKeys.v00599, maskMove70)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 3), (0, 3), #[1, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (5703047) 67108864, #[(⟨4, 13, 2, 2, #[1, 0, 0, 1]⟩, 1), (⟨4, 13, 2, 2, #[2, 0, 0, 1]⟩, -1), (⟨5, 29, 2, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 185, 4, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 59, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 5, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 62, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 6, 6, #[0, 1, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00246, maskMove74), (EN.Certificate.SharedKeys.v00819, maskMove75), (EN.Certificate.SharedKeys.v01254, maskMove76), (EN.Certificate.SharedKeys.v01384, maskMove77), (EN.Certificate.SharedKeys.v02161, maskMove78), (EN.Certificate.SharedKeys.v01967, maskMove79), (EN.Certificate.SharedKeys.v02251, maskMove80), (EN.Certificate.SharedKeys.v02733, maskMove81), (EN.Certificate.SharedKeys.v03066, maskMove82)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 3), (0, 3), #[1, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-3383303) 67108864, #[(⟨4, 13, 2, 2, #[1, 0, 0, 1]⟩, 1), (⟨4, 13, 2, 2, #[1, 0, 0, 2]⟩, -1), (⟨5, 58, 1, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 185, 4, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 62, 4, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 187, 5, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 220, 2, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 7, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 1, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00237, maskMove74), (EN.Certificate.SharedKeys.v01015, maskMove83), (EN.Certificate.SharedKeys.v01967, maskMove79), (EN.Certificate.SharedKeys.v01422, maskMove84), (EN.Certificate.SharedKeys.v02251, maskMove80), (EN.Certificate.SharedKeys.v02525, maskMove85), (EN.Certificate.SharedKeys.v02733, maskMove81), (EN.Certificate.SharedKeys.v02778, maskMove86), (EN.Certificate.SharedKeys.v03066, maskMove82)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 3), (0, 3), #[1, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-3286239) 67108864, #[(⟨4, 13, 2, 2, #[1, 0, 0, 1]⟩, 1), (⟨4, 13, 2, 2, #[1, 1, 0, 1]⟩, -1), (⟨5, 29, 4, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 59, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 62, 4, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 187, 5, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 185, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 7, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 1, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00242, maskMove74), (EN.Certificate.SharedKeys.v00869, maskMove87), (EN.Certificate.SharedKeys.v01254, maskMove76), (EN.Certificate.SharedKeys.v01913, maskMove88), (EN.Certificate.SharedKeys.v02161, maskMove78), (EN.Certificate.SharedKeys.v01422, maskMove84), (EN.Certificate.SharedKeys.v02251, maskMove80), (EN.Certificate.SharedKeys.v02778, maskMove86), (EN.Certificate.SharedKeys.v03066, maskMove82)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 3), (0, 3), #[1, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-806859) 4194304, #[(⟨4, 13, 2, 2, #[1, 0, 0, 1]⟩, 1), (⟨4, 13, 2, 2, #[1, 0, 1, 1]⟩, -1), (⟨5, 58, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 62, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 220, 2, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 185, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 7, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 1, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00239, maskMove74), (EN.Certificate.SharedKeys.v01089, maskMove89), (EN.Certificate.SharedKeys.v01384, maskMove77), (EN.Certificate.SharedKeys.v01913, maskMove88), (EN.Certificate.SharedKeys.v02161, maskMove78), (EN.Certificate.SharedKeys.v02525, maskMove85), (EN.Certificate.SharedKeys.v02733, maskMove81), (EN.Certificate.SharedKeys.v02778, maskMove86), (EN.Certificate.SharedKeys.v03066, maskMove82)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[0, 2, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-3810611) 67108864, #[(⟨3, 3, 0, 0, #[0, 2, 0]⟩, 1), (⟨3, 3, 0, 0, #[0, 3, 0]⟩, -1), (⟨4, 13, 0, 0, #[0, 2, 0, 0]⟩, -1), (⟨4, 15, 0, 0, #[0, 2, 0, 0]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 2, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00024, maskMove66), (EN.Certificate.SharedKeys.v00173, maskMove71), (EN.Certificate.SharedKeys.v00285, maskMove68), (EN.Certificate.SharedKeys.v00477, maskMove72), (EN.Certificate.SharedKeys.v00582, maskMove70)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03792
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03808

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 1
  source := 3
  destination := 3
  witness := ⟨#[0, 1, 2], #[0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 2
  source := 7
  destination := 7
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 2
  source := 23
  destination := 15
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 2
  source := 39
  destination := 15
  witness := ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 2
  source := 55
  destination := 31
  witness := ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 2
  source := 35
  destination := 13
  witness := ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 2
  source := 51
  destination := 30
  witness := ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 2
  source := 13
  destination := 13
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 3
  source := 85
  destination := 29
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 3
  source := 93
  destination := 59
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 3
  source := 341
  destination := 185
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 3
  source := 349
  destination := 187
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 3
  source := 597
  destination := 62
  witness := ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 3
  source := 605
  destination := 187
  witness := ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 3
  source := 853
  destination := 221
  witness := ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 3
  source := 861
  destination := 223
  witness := ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 2
  source := 13
  destination := 13
  witness := ⟨#[1, 0, 3, 2], #[1, 0, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 3
  source := 29
  destination := 29
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 3
  source := 285
  destination := 62
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 3
  source := 541
  destination := 185
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 3
  source := 797
  destination := 221
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 3
  source := 277
  destination := 58
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 3
  source := 789
  destination := 220
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 3
  source := 533
  destination := 58
  witness := ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 3
  source := 58
  destination := 58
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 2154
  destination := 659
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 2170
  destination := 694
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 2410
  destination := 694
  witness := ⟨#[1, 0, 2, 5, 4, 3], #[1, 0, 2, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 2426
  destination := 758
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 10346
  destination := 922
  witness := ⟨#[2, 4, 0, 1, 3, 5], #[2, 3, 0, 4, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 10362
  destination := 1749
  witness := ⟨#[0, 4, 1, 2, 5, 3], #[0, 2, 3, 5, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 4
  source := 10602
  destination := 1780
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 4
  source := 10618
  destination := 1781
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 4
  source := 18538
  destination := 922
  witness := ⟨#[4, 2, 0, 3, 1, 5], #[2, 4, 1, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 4
  source := 18554
  destination := 1780
  witness := ⟨#[1, 0, 3, 5, 4, 2], #[1, 0, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 4
  source := 18794
  destination := 1749
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 4
  source := 18810
  destination := 1781
  witness := ⟨#[2, 0, 3, 5, 4, 1], #[1, 5, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 4
  source := 26730
  destination := 1884
  witness := ⟨#[4, 5, 0, 1, 2, 3], #[2, 3, 4, 5, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 4
  source := 26746
  destination := 1885
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 4
  source := 26986
  destination := 1885
  witness := ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 4
  source := 27002
  destination := 1887
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 4
  source := 122
  destination := 122
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 4
  source := 378
  destination := 246
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 4
  source := 8314
  destination := 700
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 4
  source := 8570
  destination := 762
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 4
  source := 16506
  destination := 760
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 4
  source := 16762
  destination := 762
  witness := ⟨#[1, 0, 4, 5, 3, 2], #[1, 0, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 4
  source := 24698
  destination := 1881
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 4
  source := 24954
  destination := 1883
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 4
  source := 362
  destination := 122
  witness := ⟨#[1, 0, 2, 4, 3, 5], #[1, 0, 2, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 4
  source := 8554
  destination := 760
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 4
  source := 16746
  destination := 700
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 4
  source := 24938
  destination := 1881
  witness := ⟨#[2, 1, 3, 5, 4, 0], #[5, 1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 4
  source := 8298
  destination := 692
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 4
  source := 24682
  destination := 1880
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 16490
  destination := 692
  witness := ⟨#[2, 0, 3, 5, 1, 4], #[1, 4, 0, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 2
  source := 19
  destination := 13
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 2
  source := 51
  destination := 30
  witness := ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 3
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 3
  source := 79
  destination := 31
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 3
  source := 271
  destination := 31
  witness := ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 3
  source := 335
  destination := 63
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 3
  source := 527
  destination := 31
  witness := ⟨#[0, 3, 4, 2, 1], #[0, 4, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 3
  source := 591
  destination := 63
  witness := ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 3
  source := 783
  destination := 63
  witness := ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 3
  source := 847
  destination := 127
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 3
  source := 71
  destination := 29
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 3
  source := 327
  destination := 62
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 3
  source := 583
  destination := 62
  witness := ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 3
  source := 839
  destination := 126
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[0, 2, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-192285) 8388608, #[(⟨3, 3, 0, 0, #[0, 2, 0]⟩, 1), (⟨3, 3, 0, 0, #[1, 2, 0]⟩, -1), (⟨4, 7, 0, 0, #[0, 2, 0, 0]⟩, -1), (⟨4, 15, 0, 0, #[0, 2, 0, 0]⟩, -1), (⟨4, 15, 2, 2, #[0, 0, 0, 2]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00034, maskMove0), (EN.Certificate.SharedKeys.v00123, maskMove1), (EN.Certificate.SharedKeys.v00285, maskMove2), (EN.Certificate.SharedKeys.v00400, maskMove3), (EN.Certificate.SharedKeys.v00582, maskMove4)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[0, 2, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-2760943) 33554432, #[(⟨3, 3, 0, 0, #[0, 2, 0]⟩, 1), (⟨3, 3, 0, 0, #[0, 2, 1]⟩, -1), (⟨4, 13, 2, 2, #[0, 0, 0, 2]⟩, -1), (⟨4, 30, 1, 1, #[0, 0, 2, 0]⟩, -1), (⟨4, 15, 2, 2, #[0, 0, 0, 2]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00022, maskMove0), (EN.Certificate.SharedKeys.v00217, maskMove5), (EN.Certificate.SharedKeys.v00400, maskMove3), (EN.Certificate.SharedKeys.v00477, maskMove6), (EN.Certificate.SharedKeys.v00582, maskMove4)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 1), (0, 1), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (2179001) 67108864, #[(⟨4, 13, 0, 0, #[0, 1, 1, 0]⟩, 1), (⟨4, 13, 0, 0, #[0, 2, 1, 0]⟩, -1), (⟨5, 29, 0, 0, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 59, 0, 0, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 185, 0, 0, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 187, 0, 0, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 62, 1, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 0, 0, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00175, maskMove7), (EN.Certificate.SharedKeys.v00761, maskMove8), (EN.Certificate.SharedKeys.v01116, maskMove9), (EN.Certificate.SharedKeys.v01841, maskMove10), (EN.Certificate.SharedKeys.v02040, maskMove11), (EN.Certificate.SharedKeys.v01288, maskMove12), (EN.Certificate.SharedKeys.v02044, maskMove13), (EN.Certificate.SharedKeys.v02636, maskMove14), (EN.Certificate.SharedKeys.v03027, maskMove15)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 1), (0, 1), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-512137) 67108864, #[(⟨4, 13, 0, 0, #[0, 1, 1, 0]⟩, 1), (⟨4, 13, 0, 0, #[1, 1, 0, 1]⟩, -1), (⟨5, 29, 0, 0, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 59, 0, 0, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 0, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 185, 0, 0, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 0, 0, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00178, maskMove16), (EN.Certificate.SharedKeys.v00758, maskMove17), (EN.Certificate.SharedKeys.v01116, maskMove9), (EN.Certificate.SharedKeys.v01285, maskMove18), (EN.Certificate.SharedKeys.v02040, maskMove11), (EN.Certificate.SharedKeys.v01844, maskMove19), (EN.Certificate.SharedKeys.v02044, maskMove13), (EN.Certificate.SharedKeys.v02628, maskMove20), (EN.Certificate.SharedKeys.v03027, maskMove15)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 1), (0, 1), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-2898971) 67108864, #[(⟨4, 13, 0, 0, #[0, 1, 1, 0]⟩, 1), (⟨4, 13, 0, 0, #[0, 1, 2, 0]⟩, -1), (⟨5, 58, 1, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 185, 0, 0, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 0, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 220, 2, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 221, 2, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00172, maskMove7), (EN.Certificate.SharedKeys.v01010, maskMove21), (EN.Certificate.SharedKeys.v01285, maskMove18), (EN.Certificate.SharedKeys.v01841, maskMove10), (EN.Certificate.SharedKeys.v02040, maskMove11), (EN.Certificate.SharedKeys.v02520, maskMove22), (EN.Certificate.SharedKeys.v02628, maskMove20), (EN.Certificate.SharedKeys.v02636, maskMove14), (EN.Certificate.SharedKeys.v03027, maskMove15)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 1), (0, 1), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-1463553) 16777216, #[(⟨4, 13, 0, 0, #[0, 1, 1, 0]⟩, 1), (⟨4, 13, 0, 0, #[0, 1, 1, 1]⟩, -1), (⟨5, 58, 1, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 62, 1, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 185, 0, 0, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 187, 0, 0, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 220, 2, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 221, 2, 2, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00171, maskMove7), (EN.Certificate.SharedKeys.v01013, maskMove23), (EN.Certificate.SharedKeys.v01844, maskMove19), (EN.Certificate.SharedKeys.v01288, maskMove12), (EN.Certificate.SharedKeys.v02044, maskMove13), (EN.Certificate.SharedKeys.v02520, maskMove22), (EN.Certificate.SharedKeys.v02628, maskMove20), (EN.Certificate.SharedKeys.v02636, maskMove14), (EN.Certificate.SharedKeys.v03027, maskMove15)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1735243) 33554432, #[(⟨5, 58, 1, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 58, 1, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 659, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 694, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 694, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 758, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 922, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1749, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 922, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1749, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1884, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01006, maskMove24), (EN.Certificate.SharedKeys.v04700, maskMove25), (EN.Certificate.SharedKeys.v05070, maskMove26), (EN.Certificate.SharedKeys.v05175, maskMove27), (EN.Certificate.SharedKeys.v05825, maskMove28), (EN.Certificate.SharedKeys.v07016, maskMove29), (EN.Certificate.SharedKeys.v08232, maskMove30), (EN.Certificate.SharedKeys.v08541, maskMove31), (EN.Certificate.SharedKeys.v08715, maskMove32), (EN.Certificate.SharedKeys.v07043, maskMove33), (EN.Certificate.SharedKeys.v08619, maskMove34), (EN.Certificate.SharedKeys.v08318, maskMove35), (EN.Certificate.SharedKeys.v08890, maskMove36), (EN.Certificate.SharedKeys.v09764, maskMove37), (EN.Certificate.SharedKeys.v09984, maskMove38), (EN.Certificate.SharedKeys.v10033, maskMove39), (EN.Certificate.SharedKeys.v10181, maskMove40)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex2 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (20451) 33554432, #[(⟨5, 58, 1, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 58, 1, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 122, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 694, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 758, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1749, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 760, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1780, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01015, maskMove24), (EN.Certificate.SharedKeys.v03900, maskMove41), (EN.Certificate.SharedKeys.v04213, maskMove42), (EN.Certificate.SharedKeys.v05070, maskMove26), (EN.Certificate.SharedKeys.v05825, maskMove28), (EN.Certificate.SharedKeys.v05412, maskMove43), (EN.Certificate.SharedKeys.v06258, maskMove44), (EN.Certificate.SharedKeys.v08232, maskMove30), (EN.Certificate.SharedKeys.v08715, maskMove32), (EN.Certificate.SharedKeys.v06053, maskMove45), (EN.Certificate.SharedKeys.v06384, maskMove46), (EN.Certificate.SharedKeys.v08619, maskMove34), (EN.Certificate.SharedKeys.v08890, maskMove36), (EN.Certificate.SharedKeys.v09536, maskMove47), (EN.Certificate.SharedKeys.v09709, maskMove48), (EN.Certificate.SharedKeys.v09984, maskMove38), (EN.Certificate.SharedKeys.v10181, maskMove40)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (900125) 67108864, #[(⟨5, 58, 1, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 58, 1, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 122, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 694, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 246, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 758, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 760, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1780, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 700, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01010, maskMove24), (EN.Certificate.SharedKeys.v03952, maskMove49), (EN.Certificate.SharedKeys.v04213, maskMove42), (EN.Certificate.SharedKeys.v05175, maskMove27), (EN.Certificate.SharedKeys.v05825, maskMove28), (EN.Certificate.SharedKeys.v05970, maskMove50), (EN.Certificate.SharedKeys.v06258, maskMove44), (EN.Certificate.SharedKeys.v08541, maskMove31), (EN.Certificate.SharedKeys.v08715, maskMove32), (EN.Certificate.SharedKeys.v05480, maskMove51), (EN.Certificate.SharedKeys.v06384, maskMove46), (EN.Certificate.SharedKeys.v08318, maskMove35), (EN.Certificate.SharedKeys.v08890, maskMove36), (EN.Certificate.SharedKeys.v09603, maskMove52), (EN.Certificate.SharedKeys.v09709, maskMove48), (EN.Certificate.SharedKeys.v10033, maskMove39), (EN.Certificate.SharedKeys.v10181, maskMove40)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (494041) 67108864, #[(⟨5, 58, 1, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 58, 1, 1, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 692, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 922, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 700, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1749, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1780, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 762, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1880, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1884, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01005, maskMove24), (EN.Certificate.SharedKeys.v04939, maskMove53), (EN.Certificate.SharedKeys.v05412, maskMove43), (EN.Certificate.SharedKeys.v05970, maskMove50), (EN.Certificate.SharedKeys.v06258, maskMove44), (EN.Certificate.SharedKeys.v07016, maskMove29), (EN.Certificate.SharedKeys.v08232, maskMove30), (EN.Certificate.SharedKeys.v08541, maskMove31), (EN.Certificate.SharedKeys.v08715, maskMove32), (EN.Certificate.SharedKeys.v09494, maskMove54), (EN.Certificate.SharedKeys.v09536, maskMove47), (EN.Certificate.SharedKeys.v09603, maskMove52), (EN.Certificate.SharedKeys.v09709, maskMove48), (EN.Certificate.SharedKeys.v09764, maskMove37), (EN.Certificate.SharedKeys.v09984, maskMove38), (EN.Certificate.SharedKeys.v10033, maskMove39), (EN.Certificate.SharedKeys.v10181, maskMove40)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex3 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨58, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-3660787) 33554432, #[(⟨5, 58, 1, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 58, 1, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 692, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 922, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 760, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1780, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 700, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1749, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1880, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1884, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01004, maskMove24), (EN.Certificate.SharedKeys.v04988, maskMove55), (EN.Certificate.SharedKeys.v06053, maskMove45), (EN.Certificate.SharedKeys.v05480, maskMove51), (EN.Certificate.SharedKeys.v06384, maskMove46), (EN.Certificate.SharedKeys.v07043, maskMove33), (EN.Certificate.SharedKeys.v08619, maskMove34), (EN.Certificate.SharedKeys.v08318, maskMove35), (EN.Certificate.SharedKeys.v08890, maskMove36), (EN.Certificate.SharedKeys.v09494, maskMove54), (EN.Certificate.SharedKeys.v09536, maskMove47), (EN.Certificate.SharedKeys.v09603, maskMove52), (EN.Certificate.SharedKeys.v09709, maskMove48), (EN.Certificate.SharedKeys.v09764, maskMove37), (EN.Certificate.SharedKeys.v09984, maskMove38), (EN.Certificate.SharedKeys.v10033, maskMove39), (EN.Certificate.SharedKeys.v10181, maskMove40)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00058.vertex4 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[1, 1, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-1142761) 16777216, #[(⟨3, 3, 0, 0, #[1, 1, 0]⟩, 1), (⟨3, 3, 0, 0, #[2, 1, 0]⟩, -1), (⟨4, 7, 0, 0, #[1, 1, 0, 0]⟩, -1), (⟨4, 15, 0, 0, #[1, 1, 0, 0]⟩, -1), (⟨4, 15, 2, 2, #[1, 0, 0, 1]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00040, maskMove0), (EN.Certificate.SharedKeys.v00130, maskMove1), (EN.Certificate.SharedKeys.v00295, maskMove2), (EN.Certificate.SharedKeys.v00412, maskMove3), (EN.Certificate.SharedKeys.v00598, maskMove4)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[1, 1, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-5716127) 67108864, #[(⟨3, 3, 0, 0, #[1, 1, 0]⟩, 1), (⟨3, 3, 0, 0, #[1, 2, 0]⟩, -1), (⟨4, 13, 0, 0, #[1, 1, 0, 0]⟩, -1), (⟨4, 15, 0, 0, #[1, 1, 0, 0]⟩, -1), (⟨4, 30, 1, 1, #[1, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00034, maskMove0), (EN.Certificate.SharedKeys.v00177, maskMove56), (EN.Certificate.SharedKeys.v00295, maskMove2), (EN.Certificate.SharedKeys.v00486, maskMove57), (EN.Certificate.SharedKeys.v00598, maskMove4)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex1 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 1 ⟨3, (0, 1), (0, 1), #[1, 1, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-5784317) 33554432, #[(⟨3, 3, 0, 0, #[1, 1, 0]⟩, 1), (⟨3, 3, 0, 0, #[1, 1, 1]⟩, -1), (⟨4, 13, 2, 2, #[1, 0, 0, 1]⟩, -1), (⟨4, 15, 2, 2, #[1, 0, 0, 1]⟩, -1), (⟨4, 30, 1, 1, #[1, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00032, maskMove0), (EN.Certificate.SharedKeys.v00236, maskMove5), (EN.Certificate.SharedKeys.v00412, maskMove3), (EN.Certificate.SharedKeys.v00486, maskMove57), (EN.Certificate.SharedKeys.v00598, maskMove4)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00003.vertex2 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 2 ⟨7, (0, 1), (0, 1), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-843887) 33554432, #[(⟨4, 7, 0, 0, #[0, 1, 0, 1]⟩, 1), (⟨4, 7, 0, 0, #[1, 1, 0, 1]⟩, -1), (⟨5, 15, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 31, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 31, 2, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 31, 2, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 63, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 127, 1, 1, #[0, 0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00131, maskMove1), (EN.Certificate.SharedKeys.v00731, maskMove58), (EN.Certificate.SharedKeys.v00884, maskMove59), (EN.Certificate.SharedKeys.v00945, maskMove60), (EN.Certificate.SharedKeys.v01527, maskMove61), (EN.Certificate.SharedKeys.v00949, maskMove62), (EN.Certificate.SharedKeys.v01528, maskMove63), (EN.Certificate.SharedKeys.v01624, maskMove64), (EN.Certificate.SharedKeys.v01780, maskMove65)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 2 ⟨7, (0, 1), (0, 1), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (2910579) 33554432, #[(⟨4, 7, 0, 0, #[0, 1, 0, 1]⟩, 1), (⟨4, 7, 0, 0, #[0, 2, 0, 1]⟩, -1), (⟨5, 29, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 31, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 126, 1, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 127, 1, 1, #[0, 0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00124, maskMove1), (EN.Certificate.SharedKeys.v00757, maskMove66), (EN.Certificate.SharedKeys.v00884, maskMove59), (EN.Certificate.SharedKeys.v01279, maskMove67), (EN.Certificate.SharedKeys.v01527, maskMove61), (EN.Certificate.SharedKeys.v01280, maskMove68), (EN.Certificate.SharedKeys.v01528, maskMove63), (EN.Certificate.SharedKeys.v01699, maskMove69), (EN.Certificate.SharedKeys.v01780, maskMove65)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03808
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03824

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 2
  source := 7
  destination := 7
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 3
  source := 519
  destination := 29
  witness := ⟨#[0, 3, 4, 1, 2], #[0, 3, 4, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 3
  source := 527
  destination := 31
  witness := ⟨#[0, 3, 4, 2, 1], #[0, 4, 3, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 3
  source := 583
  destination := 62
  witness := ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 3
  source := 591
  destination := 63
  witness := ⟨#[0, 2, 4, 3, 1], #[0, 4, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 3
  source := 775
  destination := 62
  witness := ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 3
  source := 783
  destination := 63
  witness := ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 3
  source := 839
  destination := 126
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 3
  source := 847
  destination := 127
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 3
  source := 263
  destination := 29
  witness := ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 3
  source := 271
  destination := 31
  witness := ⟨#[0, 3, 1, 4, 2], #[0, 2, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 3
  source := 327
  destination := 62
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 3
  source := 335
  destination := 63
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 3
  source := 29
  destination := 29
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 61
  destination := 61
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 4
  source := 317
  destination := 123
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 2109
  destination := 126
  witness := ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 4
  source := 2365
  destination := 635
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 8253
  destination := 663
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 8509
  destination := 695
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 10301
  destination := 701
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 10557
  destination := 763
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 16445
  destination := 663
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 16701
  destination := 695
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 18493
  destination := 701
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 18749
  destination := 763
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 24637
  destination := 923
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 24893
  destination := 955
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 26685
  destination := 957
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 26941
  destination := 959
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 8237
  destination := 659
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 4
  source := 8493
  destination := 693
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 4
  source := 10285
  destination := 700
  witness := ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 4
  source := 10541
  destination := 762
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 4
  source := 24621
  destination := 922
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 4
  source := 24877
  destination := 954
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 4
  source := 26669
  destination := 956
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 4
  source := 26925
  destination := 958
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 4
  source := 301
  destination := 121
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 4
  source := 2349
  destination := 633
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 4
  source := 16685
  destination := 693
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 4
  source := 18733
  destination := 762
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 4
  source := 2093
  destination := 122
  witness := ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 4
  source := 18477
  destination := 700
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 4
  source := 16429
  destination := 659
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 2
  source := 13
  destination := 13
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 3
  source := 85
  destination := 29
  witness := ⟨#[1, 0, 3, 2, 4], #[1, 0, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 3
  source := 93
  destination := 59
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 3
  source := 341
  destination := 185
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 3
  source := 349
  destination := 187
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 3
  source := 597
  destination := 62
  witness := ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 3
  source := 605
  destination := 187
  witness := ⟨#[1, 0, 4, 3, 2], #[1, 0, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 3
  source := 853
  destination := 221
  witness := ⟨#[3, 0, 4, 2, 1], #[1, 4, 3, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 3
  source := 861
  destination := 223
  witness := ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 2
  source := 13
  destination := 13
  witness := ⟨#[1, 0, 3, 2], #[1, 0, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 3
  source := 285
  destination := 62
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 3
  source := 541
  destination := 185
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 3
  source := 797
  destination := 221
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 3
  source := 533
  destination := 58
  witness := ⟨#[2, 0, 4, 1, 3], #[1, 3, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 3
  source := 789
  destination := 220
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 3
  source := 277
  destination := 58
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 61
  destination := 61
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 16445
  destination := 663
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 18477
  destination := 700
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 10285
  destination := 700
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 8237
  destination := 659
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 2 ⟨7, (0, 1), (0, 1), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (148425) 16777216, #[(⟨4, 7, 0, 0, #[0, 1, 0, 1]⟩, 1), (⟨4, 7, 0, 0, #[0, 1, 0, 2]⟩, -1), (⟨5, 29, 2, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 31, 2, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 62, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 63, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 126, 1, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 127, 1, 1, #[0, 0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00121, maskMove0), (EN.Certificate.SharedKeys.v00814, maskMove1), (EN.Certificate.SharedKeys.v00949, maskMove2), (EN.Certificate.SharedKeys.v01280, maskMove3), (EN.Certificate.SharedKeys.v01528, maskMove4), (EN.Certificate.SharedKeys.v01376, maskMove5), (EN.Certificate.SharedKeys.v01624, maskMove6), (EN.Certificate.SharedKeys.v01699, maskMove7), (EN.Certificate.SharedKeys.v01780, maskMove8)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 2 ⟨7, (0, 1), (0, 1), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-2481993) 67108864, #[(⟨4, 7, 0, 0, #[0, 1, 0, 1]⟩, 1), (⟨4, 7, 0, 0, #[0, 1, 1, 1]⟩, -1), (⟨5, 29, 2, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 31, 2, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 62, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 63, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 126, 1, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 127, 1, 1, #[0, 0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00122, maskMove0), (EN.Certificate.SharedKeys.v00806, maskMove9), (EN.Certificate.SharedKeys.v00945, maskMove10), (EN.Certificate.SharedKeys.v01279, maskMove11), (EN.Certificate.SharedKeys.v01527, maskMove12), (EN.Certificate.SharedKeys.v01376, maskMove5), (EN.Certificate.SharedKeys.v01624, maskMove6), (EN.Certificate.SharedKeys.v01699, maskMove7), (EN.Certificate.SharedKeys.v01780, maskMove8)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00007.vertex2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-4335813) 67108864, #[(⟨5, 29, 2, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 29, 2, 2, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 61, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 663, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 123, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 126, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 635, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 663, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 923, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 695, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 955, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 957, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00819, maskMove13), (EN.Certificate.SharedKeys.v03813, maskMove14), (EN.Certificate.SharedKeys.v04025, maskMove15), (EN.Certificate.SharedKeys.v04100, maskMove16), (EN.Certificate.SharedKeys.v04598, maskMove17), (EN.Certificate.SharedKeys.v04786, maskMove18), (EN.Certificate.SharedKeys.v05307, maskMove19), (EN.Certificate.SharedKeys.v05583, maskMove20), (EN.Certificate.SharedKeys.v06510, maskMove21), (EN.Certificate.SharedKeys.v04817, maskMove22), (EN.Certificate.SharedKeys.v05340, maskMove23), (EN.Certificate.SharedKeys.v05617, maskMove24), (EN.Certificate.SharedKeys.v06551, maskMove25), (EN.Certificate.SharedKeys.v07157, maskMove26), (EN.Certificate.SharedKeys.v07530, maskMove27), (EN.Certificate.SharedKeys.v07680, maskMove28), (EN.Certificate.SharedKeys.v08043, maskMove29)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-2186095) 67108864, #[(⟨5, 29, 2, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 29, 2, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 659, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 663, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 693, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 700, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 922, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 923, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 954, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 955, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 956, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 957, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 958, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00807, maskMove13), (EN.Certificate.SharedKeys.v04699, maskMove30), (EN.Certificate.SharedKeys.v04786, maskMove18), (EN.Certificate.SharedKeys.v05015, maskMove31), (EN.Certificate.SharedKeys.v05307, maskMove19), (EN.Certificate.SharedKeys.v05412, maskMove32), (EN.Certificate.SharedKeys.v05583, maskMove20), (EN.Certificate.SharedKeys.v06258, maskMove33), (EN.Certificate.SharedKeys.v06510, maskMove21), (EN.Certificate.SharedKeys.v07039, maskMove34), (EN.Certificate.SharedKeys.v07157, maskMove26), (EN.Certificate.SharedKeys.v07440, maskMove35), (EN.Certificate.SharedKeys.v07530, maskMove27), (EN.Certificate.SharedKeys.v07596, maskMove36), (EN.Certificate.SharedKeys.v07680, maskMove28), (EN.Certificate.SharedKeys.v07843, maskMove37), (EN.Certificate.SharedKeys.v08043, maskMove29)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (663889) 33554432, #[(⟨5, 29, 2, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 29, 2, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 121, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 123, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 693, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 633, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 635, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 693, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 695, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 955, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00814, maskMove13), (EN.Certificate.SharedKeys.v03884, maskMove38), (EN.Certificate.SharedKeys.v04025, maskMove15), (EN.Certificate.SharedKeys.v04516, maskMove39), (EN.Certificate.SharedKeys.v04598, maskMove17), (EN.Certificate.SharedKeys.v05015, maskMove31), (EN.Certificate.SharedKeys.v05307, maskMove19), (EN.Certificate.SharedKeys.v06258, maskMove33), (EN.Certificate.SharedKeys.v06510, maskMove21), (EN.Certificate.SharedKeys.v05045, maskMove40), (EN.Certificate.SharedKeys.v05340, maskMove23), (EN.Certificate.SharedKeys.v06299, maskMove41), (EN.Certificate.SharedKeys.v06551, maskMove25), (EN.Certificate.SharedKeys.v07440, maskMove35), (EN.Certificate.SharedKeys.v07530, maskMove27), (EN.Certificate.SharedKeys.v07843, maskMove37), (EN.Certificate.SharedKeys.v08043, maskMove29)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-346677) 16777216, #[(⟨5, 29, 2, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 29, 2, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 122, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 126, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 700, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 633, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 635, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 700, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 956, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 957, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00810, maskMove13), (EN.Certificate.SharedKeys.v03924, maskMove42), (EN.Certificate.SharedKeys.v04100, maskMove16), (EN.Certificate.SharedKeys.v04516, maskMove39), (EN.Certificate.SharedKeys.v04598, maskMove17), (EN.Certificate.SharedKeys.v05412, maskMove32), (EN.Certificate.SharedKeys.v05583, maskMove20), (EN.Certificate.SharedKeys.v06258, maskMove33), (EN.Certificate.SharedKeys.v06510, maskMove21), (EN.Certificate.SharedKeys.v05450, maskMove43), (EN.Certificate.SharedKeys.v05617, maskMove24), (EN.Certificate.SharedKeys.v06299, maskMove41), (EN.Certificate.SharedKeys.v06551, maskMove25), (EN.Certificate.SharedKeys.v07596, maskMove36), (EN.Certificate.SharedKeys.v07680, maskMove28), (EN.Certificate.SharedKeys.v07843, maskMove37), (EN.Certificate.SharedKeys.v08043, maskMove29)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 3), (0, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-382305) 4194304, #[(⟨5, 29, 2, 2, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 29, 2, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 659, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 663, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 922, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 923, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 693, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 695, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 955, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 700, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 956, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 957, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00806, maskMove13), (EN.Certificate.SharedKeys.v04728, maskMove44), (EN.Certificate.SharedKeys.v04817, maskMove22), (EN.Certificate.SharedKeys.v05045, maskMove40), (EN.Certificate.SharedKeys.v05340, maskMove23), (EN.Certificate.SharedKeys.v05450, maskMove43), (EN.Certificate.SharedKeys.v05617, maskMove24), (EN.Certificate.SharedKeys.v06299, maskMove41), (EN.Certificate.SharedKeys.v06551, maskMove25), (EN.Certificate.SharedKeys.v07039, maskMove34), (EN.Certificate.SharedKeys.v07157, maskMove26), (EN.Certificate.SharedKeys.v07440, maskMove35), (EN.Certificate.SharedKeys.v07530, maskMove27), (EN.Certificate.SharedKeys.v07596, maskMove36), (EN.Certificate.SharedKeys.v07680, maskMove28), (EN.Certificate.SharedKeys.v07843, maskMove37), (EN.Certificate.SharedKeys.v08043, maskMove29)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex4 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (973533) 16777216, #[(⟨4, 13, 0, 0, #[0, 1, 0, 0]⟩, 1), (⟨4, 13, 0, 0, #[0, 2, 0, 0]⟩, -1), (⟨5, 29, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 59, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 185, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00173, maskMove45), (EN.Certificate.SharedKeys.v00760, maskMove46), (EN.Certificate.SharedKeys.v01114, maskMove47), (EN.Certificate.SharedKeys.v01839, maskMove48), (EN.Certificate.SharedKeys.v02038, maskMove49), (EN.Certificate.SharedKeys.v01287, maskMove50), (EN.Certificate.SharedKeys.v02043, maskMove51), (EN.Certificate.SharedKeys.v02635, maskMove52), (EN.Certificate.SharedKeys.v03025, maskMove53)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-4644271) 67108864, #[(⟨4, 13, 0, 0, #[0, 1, 0, 0]⟩, 1), (⟨4, 13, 0, 0, #[1, 1, 0, 0]⟩, -1), (⟨5, 29, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 59, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 185, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00177, maskMove54), (EN.Certificate.SharedKeys.v00756, maskMove13), (EN.Certificate.SharedKeys.v01114, maskMove47), (EN.Certificate.SharedKeys.v01278, maskMove55), (EN.Certificate.SharedKeys.v02038, maskMove49), (EN.Certificate.SharedKeys.v01843, maskMove56), (EN.Certificate.SharedKeys.v02043, maskMove51), (EN.Certificate.SharedKeys.v02623, maskMove57), (EN.Certificate.SharedKeys.v03025, maskMove53)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-4306797) 33554432, #[(⟨4, 13, 0, 0, #[0, 1, 0, 0]⟩, 1), (⟨4, 13, 0, 0, #[0, 1, 0, 1]⟩, -1), (⟨5, 58, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 1, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 185, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 187, 0, 0, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 220, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00168, maskMove45), (EN.Certificate.SharedKeys.v01012, maskMove58), (EN.Certificate.SharedKeys.v01843, maskMove56), (EN.Certificate.SharedKeys.v01287, maskMove50), (EN.Certificate.SharedKeys.v02043, maskMove51), (EN.Certificate.SharedKeys.v02516, maskMove59), (EN.Certificate.SharedKeys.v02623, maskMove57), (EN.Certificate.SharedKeys.v02635, maskMove52), (EN.Certificate.SharedKeys.v03025, maskMove53)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex3 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 2 ⟨13, (0, 1), (0, 1), #[0, 1, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (5983851) 67108864, #[(⟨4, 13, 0, 0, #[0, 1, 0, 0]⟩, 1), (⟨4, 13, 0, 0, #[0, 1, 1, 0]⟩, -1), (⟨5, 58, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 185, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 62, 1, 1, #[0, 0, 1, 0, 0]⟩, -1), (⟨5, 187, 0, 0, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 220, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 221, 2, 2, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 2, #[0, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00170, maskMove45), (EN.Certificate.SharedKeys.v01003, maskMove60), (EN.Certificate.SharedKeys.v01278, maskMove55), (EN.Certificate.SharedKeys.v01839, maskMove48), (EN.Certificate.SharedKeys.v02038, maskMove49), (EN.Certificate.SharedKeys.v02516, maskMove59), (EN.Certificate.SharedKeys.v02623, maskMove57), (EN.Certificate.SharedKeys.v02635, maskMove52), (EN.Certificate.SharedKeys.v03025, maskMove53)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00013.vertex2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-3436151) 67108864, #[(⟨5, 29, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 29, 0, 0, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 61, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 123, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 663, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 126, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 635, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 663, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 695, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 923, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 955, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 957, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00761, maskMove13), (EN.Certificate.SharedKeys.v03796, maskMove61), (EN.Certificate.SharedKeys.v03968, maskMove15), (EN.Certificate.SharedKeys.v04069, maskMove16), (EN.Certificate.SharedKeys.v04561, maskMove17), (EN.Certificate.SharedKeys.v04752, maskMove18), (EN.Certificate.SharedKeys.v05214, maskMove19), (EN.Certificate.SharedKeys.v05540, maskMove20), (EN.Certificate.SharedKeys.v06460, maskMove21), (EN.Certificate.SharedKeys.v04754, maskMove62), (EN.Certificate.SharedKeys.v05216, maskMove23), (EN.Certificate.SharedKeys.v05541, maskMove24), (EN.Certificate.SharedKeys.v06461, maskMove25), (EN.Certificate.SharedKeys.v07130, maskMove26), (EN.Certificate.SharedKeys.v07498, maskMove27), (EN.Certificate.SharedKeys.v07649, maskMove28), (EN.Certificate.SharedKeys.v08023, maskMove29)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (42315) 33554432, #[(⟨5, 29, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 29, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 121, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 123, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 693, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 633, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 635, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 693, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 695, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 955, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00757, maskMove13), (EN.Certificate.SharedKeys.v03874, maskMove38), (EN.Certificate.SharedKeys.v03968, maskMove15), (EN.Certificate.SharedKeys.v04493, maskMove39), (EN.Certificate.SharedKeys.v04561, maskMove17), (EN.Certificate.SharedKeys.v04991, maskMove31), (EN.Certificate.SharedKeys.v05214, maskMove19), (EN.Certificate.SharedKeys.v06208, maskMove33), (EN.Certificate.SharedKeys.v06460, maskMove21), (EN.Certificate.SharedKeys.v04992, maskMove40), (EN.Certificate.SharedKeys.v05216, maskMove23), (EN.Certificate.SharedKeys.v06209, maskMove41), (EN.Certificate.SharedKeys.v06461, maskMove25), (EN.Certificate.SharedKeys.v07408, maskMove35), (EN.Certificate.SharedKeys.v07498, maskMove27), (EN.Certificate.SharedKeys.v07823, maskMove37), (EN.Certificate.SharedKeys.v08023, maskMove29)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex1 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (1323) 262144, #[(⟨5, 29, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 29, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 659, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 663, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 693, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 700, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 922, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 923, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 955, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 956, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 957, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00751, maskMove13), (EN.Certificate.SharedKeys.v04698, maskMove44), (EN.Certificate.SharedKeys.v04754, maskMove62), (EN.Certificate.SharedKeys.v04992, maskMove40), (EN.Certificate.SharedKeys.v05216, maskMove23), (EN.Certificate.SharedKeys.v05411, maskMove63), (EN.Certificate.SharedKeys.v05541, maskMove24), (EN.Certificate.SharedKeys.v06209, maskMove41), (EN.Certificate.SharedKeys.v06461, maskMove25), (EN.Certificate.SharedKeys.v07012, maskMove34), (EN.Certificate.SharedKeys.v07130, maskMove26), (EN.Certificate.SharedKeys.v07408, maskMove35), (EN.Certificate.SharedKeys.v07498, maskMove27), (EN.Certificate.SharedKeys.v07565, maskMove36), (EN.Certificate.SharedKeys.v07649, maskMove28), (EN.Certificate.SharedKeys.v07823, maskMove37), (EN.Certificate.SharedKeys.v08023, maskMove29)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex4 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (708587) 33554432, #[(⟨5, 29, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 29, 0, 0, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 122, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 126, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 633, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 635, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 700, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 700, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 956, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 957, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00754, maskMove13), (EN.Certificate.SharedKeys.v03898, maskMove42), (EN.Certificate.SharedKeys.v04069, maskMove16), (EN.Certificate.SharedKeys.v04493, maskMove39), (EN.Certificate.SharedKeys.v04561, maskMove17), (EN.Certificate.SharedKeys.v05410, maskMove64), (EN.Certificate.SharedKeys.v05540, maskMove20), (EN.Certificate.SharedKeys.v06208, maskMove33), (EN.Certificate.SharedKeys.v06460, maskMove21), (EN.Certificate.SharedKeys.v05411, maskMove63), (EN.Certificate.SharedKeys.v05541, maskMove24), (EN.Certificate.SharedKeys.v06209, maskMove41), (EN.Certificate.SharedKeys.v06461, maskMove25), (EN.Certificate.SharedKeys.v07565, maskMove36), (EN.Certificate.SharedKeys.v07649, maskMove28), (EN.Certificate.SharedKeys.v07823, maskMove37), (EN.Certificate.SharedKeys.v08023, maskMove29)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨29, (0, 1), (0, 1), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-2923213) 67108864, #[(⟨5, 29, 0, 0, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 29, 0, 0, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 659, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 663, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 693, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 695, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 922, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 923, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 954, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 955, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 700, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 763, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 956, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 957, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00752, maskMove13), (EN.Certificate.SharedKeys.v04695, maskMove65), (EN.Certificate.SharedKeys.v04752, maskMove18), (EN.Certificate.SharedKeys.v04991, maskMove31), (EN.Certificate.SharedKeys.v05214, maskMove19), (EN.Certificate.SharedKeys.v05410, maskMove64), (EN.Certificate.SharedKeys.v05540, maskMove20), (EN.Certificate.SharedKeys.v06208, maskMove33), (EN.Certificate.SharedKeys.v06460, maskMove21), (EN.Certificate.SharedKeys.v07012, maskMove34), (EN.Certificate.SharedKeys.v07130, maskMove26), (EN.Certificate.SharedKeys.v07408, maskMove35), (EN.Certificate.SharedKeys.v07498, maskMove27), (EN.Certificate.SharedKeys.v07565, maskMove36), (EN.Certificate.SharedKeys.v07649, maskMove28), (EN.Certificate.SharedKeys.v07823, maskMove37), (EN.Certificate.SharedKeys.v08023, maskMove29)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00029.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03824
end
