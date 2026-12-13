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
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759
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
public import ENReplay.Keys.P032
public import ENReplay.Keys.P034
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P041
public import ENReplay.Keys.P044
public import ENReplay.Keys.P045
public import ENReplay.Keys.P050
public import ENReplay.Keys.P051
public import ENReplay.Keys.P052
public import ENReplay.Keys.P053

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows06464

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
  level := 3
  source := 191
  destination := 191
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 2671
  destination := 759
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 2687
  destination := 767
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 10863
  destination := 1783
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 10879
  destination := 1791
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 19055
  destination := 5950
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 19071
  destination := 5951
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 27247
  destination := 6014
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 27263
  destination := 6015
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 17007
  destination := 5873
  witness := ⟨#[1, 2, 3, 4, 0, 5], #[4, 0, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 17023
  destination := 5919
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 25199
  destination := 5950
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 25215
  destination := 5951
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 759
  destination := 759
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 2551
  destination := 2551
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 3575
  destination := 3055
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 18935
  destination := 6895
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 19959
  destination := 7151
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 133623
  destination := 6895
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 134647
  destination := 7151
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 150007
  destination := 39663
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 151031
  destination := 39919
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 526839
  destination := 39550
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 527863
  destination := 41967
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 543223
  destination := 43895
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 544247
  destination := 44015
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 657911
  destination := 43895
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 658935
  destination := 44015
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 674295
  destination := 48047
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 675319
  destination := 48111
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1051127
  destination := 41965
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1052151
  destination := 41967
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1067511
  destination := 44013
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1068535
  destination := 44015
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1182199
  destination := 44013
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1183223
  destination := 44015
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1198583
  destination := 48109
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1199607
  destination := 48111
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1575415
  destination := 48625
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1576439
  destination := 48627
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1591799
  destination := 48629
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1592823
  destination := 48631
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1706487
  destination := 48629
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1707511
  destination := 48631
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1722871
  destination := 48637
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1723895
  destination := 48639
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 3543
  destination := 2551
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 19927
  destination := 6895
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 134615
  destination := 6895
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 150999
  destination := 39663
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 527831
  destination := 41965
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 544215
  destination := 44013
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 658903
  destination := 44013
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 675287
  destination := 48109
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1052119
  destination := 39550
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1068503
  destination := 43895
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1183191
  destination := 43895
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1199575
  destination := 48047
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1576407
  destination := 48625
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1592791
  destination := 48629
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1707479
  destination := 48629
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1723863
  destination := 48637
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 759
  destination := 759
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 18903
  destination := 6887
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 149975
  destination := 39655
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 543191
  destination := 43891
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 674263
  destination := 48045
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 1067479
  destination := 43891
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1198551
  destination := 48045
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 1591767
  destination := 48628
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1722839
  destination := 48636
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 526807
  destination := 39534
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 657879
  destination := 43891
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 1575383
  destination := 48624
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 1706455
  destination := 48628
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 1051095
  destination := 39534
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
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
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 3
  source := 439
  destination := 191
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 3
  source := 447
  destination := 255
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 3
  source := 503
  destination := 255
  witness := ⟨#[2, 0, 1, 3, 4], #[1, 2, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 3
  source := 511
  destination := 511
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 3
  source := 951
  destination := 255
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 3
  source := 959
  destination := 511
  witness := ⟨#[2, 3, 1, 0, 4], #[3, 2, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 3
  source := 1015
  destination := 511
  witness := ⟨#[3, 2, 1, 0, 4], #[3, 2, 1, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 3
  source := 1023
  destination := 1023
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 3
  source := 255
  destination := 255
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 3
  source := 703
  destination := 255
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 3
  source := 767
  destination := 511
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 4
  source := 639
  destination := 639
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 4
  source := 8831
  destination := 767
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-321949) 33554432, #[(⟨5, 191, 0, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 759, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1791, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 5879, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 6015, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 6142, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02318, maskMove0), (EN.Certificate.SharedKeys.v05899, maskMove1), (EN.Certificate.SharedKeys.v06834, maskMove2), (EN.Certificate.SharedKeys.v08933, maskMove3), (EN.Certificate.SharedKeys.v09380, maskMove4), (EN.Certificate.SharedKeys.v08933, maskMove5), (EN.Certificate.SharedKeys.v09380, maskMove6), (EN.Certificate.SharedKeys.v12153, maskMove7), (EN.Certificate.SharedKeys.v12248, maskMove8), (EN.Certificate.SharedKeys.v13044, maskMove9), (EN.Certificate.SharedKeys.v13205, maskMove10), (EN.Certificate.SharedKeys.v13850, maskMove11), (EN.Certificate.SharedKeys.v14126, maskMove12), (EN.Certificate.SharedKeys.v13850, maskMove13), (EN.Certificate.SharedKeys.v14126, maskMove14), (EN.Certificate.SharedKeys.v14342, maskMove15), (EN.Certificate.SharedKeys.v14434, maskMove16)]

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
  replayPatternAt 3 ⟨191, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-1334801) 67108864, #[(⟨5, 191, 0, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 759, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02317, maskMove17), (EN.Certificate.SharedKeys.v05922, maskMove18), (EN.Certificate.SharedKeys.v06879, maskMove19), (EN.Certificate.SharedKeys.v08933, maskMove3), (EN.Certificate.SharedKeys.v09380, maskMove4), (EN.Certificate.SharedKeys.v08979, maskMove20), (EN.Certificate.SharedKeys.v09416, maskMove21), (EN.Certificate.SharedKeys.v12153, maskMove7), (EN.Certificate.SharedKeys.v12248, maskMove8), (EN.Certificate.SharedKeys.v13071, maskMove22), (EN.Certificate.SharedKeys.v13249, maskMove23), (EN.Certificate.SharedKeys.v13850, maskMove11), (EN.Certificate.SharedKeys.v14126, maskMove12), (EN.Certificate.SharedKeys.v13903, maskMove24), (EN.Certificate.SharedKeys.v14179, maskMove25), (EN.Certificate.SharedKeys.v14342, maskMove15), (EN.Certificate.SharedKeys.v14434, maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (-1334801) 67108864, #[(⟨5, 191, 0, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 759, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-592953) 67108864, #[(⟨5, 191, 0, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 5873, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 5951, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6014, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 6015, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 6014, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02316, maskMove0), (EN.Certificate.SharedKeys.v11956, maskMove26), (EN.Certificate.SharedKeys.v12453, maskMove27), (EN.Certificate.SharedKeys.v13044, maskMove9), (EN.Certificate.SharedKeys.v13205, maskMove10), (EN.Certificate.SharedKeys.v13071, maskMove22), (EN.Certificate.SharedKeys.v13249, maskMove23), (EN.Certificate.SharedKeys.v13850, maskMove11), (EN.Certificate.SharedKeys.v14126, maskMove12), (EN.Certificate.SharedKeys.v13071, maskMove28), (EN.Certificate.SharedKeys.v13249, maskMove29), (EN.Certificate.SharedKeys.v13850, maskMove13), (EN.Certificate.SharedKeys.v14126, maskMove14), (EN.Certificate.SharedKeys.v13903, maskMove24), (EN.Certificate.SharedKeys.v14179, maskMove25), (EN.Certificate.SharedKeys.v14342, maskMove15), (EN.Certificate.SharedKeys.v14434, maskMove16)]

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
  replayPatternAt 4 ⟨759, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-330459) 16777216, #[(⟨6, 759, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7151, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39663, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39919, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48047, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48109, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48631, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48637, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05900, maskMove30), (EN.Certificate.SharedKeys.v16487, maskMove31), (EN.Certificate.SharedKeys.v17257, maskMove32), (EN.Certificate.SharedKeys.v18561, maskMove33), (EN.Certificate.SharedKeys.v19358, maskMove34), (EN.Certificate.SharedKeys.v18561, maskMove35), (EN.Certificate.SharedKeys.v19358, maskMove36), (EN.Certificate.SharedKeys.v22615, maskMove37), (EN.Certificate.SharedKeys.v23184, maskMove38), (EN.Certificate.SharedKeys.v22399, maskMove39), (EN.Certificate.SharedKeys.v24367, maskMove40), (EN.Certificate.SharedKeys.v26220, maskMove41), (EN.Certificate.SharedKeys.v26909, maskMove42), (EN.Certificate.SharedKeys.v26220, maskMove43), (EN.Certificate.SharedKeys.v26909, maskMove44), (EN.Certificate.SharedKeys.v30369, maskMove45), (EN.Certificate.SharedKeys.v30830, maskMove46), (EN.Certificate.SharedKeys.v24296, maskMove47), (EN.Certificate.SharedKeys.v24370, maskMove48), (EN.Certificate.SharedKeys.v26780, maskMove49), (EN.Certificate.SharedKeys.v26913, maskMove50), (EN.Certificate.SharedKeys.v26780, maskMove51), (EN.Certificate.SharedKeys.v26913, maskMove52), (EN.Certificate.SharedKeys.v30781, maskMove53), (EN.Certificate.SharedKeys.v30833, maskMove54), (EN.Certificate.SharedKeys.v31676, maskMove55), (EN.Certificate.SharedKeys.v31718, maskMove56), (EN.Certificate.SharedKeys.v31814, maskMove57), (EN.Certificate.SharedKeys.v31880, maskMove58), (EN.Certificate.SharedKeys.v31814, maskMove59), (EN.Certificate.SharedKeys.v31880, maskMove60), (EN.Certificate.SharedKeys.v31968, maskMove61), (EN.Certificate.SharedKeys.v32019, maskMove62)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨759, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-465899) 33554432, #[(⟨6, 759, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7151, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39663, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39919, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48109, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48047, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48631, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48637, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05899, maskMove30), (EN.Certificate.SharedKeys.v16489, maskMove63), (EN.Certificate.SharedKeys.v17257, maskMove32), (EN.Certificate.SharedKeys.v18564, maskMove64), (EN.Certificate.SharedKeys.v19358, maskMove34), (EN.Certificate.SharedKeys.v18564, maskMove65), (EN.Certificate.SharedKeys.v19358, maskMove36), (EN.Certificate.SharedKeys.v22617, maskMove66), (EN.Certificate.SharedKeys.v23184, maskMove38), (EN.Certificate.SharedKeys.v24295, maskMove67), (EN.Certificate.SharedKeys.v24367, maskMove40), (EN.Certificate.SharedKeys.v26776, maskMove68), (EN.Certificate.SharedKeys.v26909, maskMove42), (EN.Certificate.SharedKeys.v26776, maskMove69), (EN.Certificate.SharedKeys.v26909, maskMove44), (EN.Certificate.SharedKeys.v30778, maskMove70), (EN.Certificate.SharedKeys.v30830, maskMove46), (EN.Certificate.SharedKeys.v22400, maskMove71), (EN.Certificate.SharedKeys.v24370, maskMove48), (EN.Certificate.SharedKeys.v26222, maskMove72), (EN.Certificate.SharedKeys.v26913, maskMove50), (EN.Certificate.SharedKeys.v26222, maskMove73), (EN.Certificate.SharedKeys.v26913, maskMove52), (EN.Certificate.SharedKeys.v30371, maskMove74), (EN.Certificate.SharedKeys.v30833, maskMove54), (EN.Certificate.SharedKeys.v31678, maskMove75), (EN.Certificate.SharedKeys.v31718, maskMove56), (EN.Certificate.SharedKeys.v31817, maskMove76), (EN.Certificate.SharedKeys.v31880, maskMove58), (EN.Certificate.SharedKeys.v31817, maskMove77), (EN.Certificate.SharedKeys.v31880, maskMove60), (EN.Certificate.SharedKeys.v31970, maskMove78), (EN.Certificate.SharedKeys.v32019, maskMove62)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex1 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨759, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (306623) 33554432, #[(⟨6, 759, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6887, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39919, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05898, maskMove79), (EN.Certificate.SharedKeys.v18377, maskMove80), (EN.Certificate.SharedKeys.v18561, maskMove33), (EN.Certificate.SharedKeys.v18564, maskMove64), (EN.Certificate.SharedKeys.v19358, maskMove34), (EN.Certificate.SharedKeys.v22502, maskMove81), (EN.Certificate.SharedKeys.v22615, maskMove37), (EN.Certificate.SharedKeys.v22617, maskMove66), (EN.Certificate.SharedKeys.v23184, maskMove38), (EN.Certificate.SharedKeys.v26030, maskMove82), (EN.Certificate.SharedKeys.v26220, maskMove41), (EN.Certificate.SharedKeys.v26776, maskMove68), (EN.Certificate.SharedKeys.v26909, maskMove42), (EN.Certificate.SharedKeys.v30326, maskMove83), (EN.Certificate.SharedKeys.v30369, maskMove45), (EN.Certificate.SharedKeys.v30778, maskMove70), (EN.Certificate.SharedKeys.v30830, maskMove46), (EN.Certificate.SharedKeys.v26032, maskMove84), (EN.Certificate.SharedKeys.v26780, maskMove49), (EN.Certificate.SharedKeys.v26222, maskMove72), (EN.Certificate.SharedKeys.v26913, maskMove50), (EN.Certificate.SharedKeys.v30328, maskMove85), (EN.Certificate.SharedKeys.v30781, maskMove53), (EN.Certificate.SharedKeys.v30371, maskMove74), (EN.Certificate.SharedKeys.v30833, maskMove54), (EN.Certificate.SharedKeys.v31751, maskMove86), (EN.Certificate.SharedKeys.v31814, maskMove57), (EN.Certificate.SharedKeys.v31817, maskMove76), (EN.Certificate.SharedKeys.v31880, maskMove58), (EN.Certificate.SharedKeys.v31916, maskMove87), (EN.Certificate.SharedKeys.v31968, maskMove61), (EN.Certificate.SharedKeys.v31970, maskMove78), (EN.Certificate.SharedKeys.v32019, maskMove62)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex2 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (306623) 33554432, #[(⟨6, 759, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6887, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39919, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨759, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-762271) 67108864, #[(⟨6, 759, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39534, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43895, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48045, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48629, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48629, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48631, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48636, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05897, maskMove30), (EN.Certificate.SharedKeys.v21960, maskMove88), (EN.Certificate.SharedKeys.v22399, maskMove39), (EN.Certificate.SharedKeys.v24295, maskMove67), (EN.Certificate.SharedKeys.v24367, maskMove40), (EN.Certificate.SharedKeys.v26030, maskMove82), (EN.Certificate.SharedKeys.v26220, maskMove41), (EN.Certificate.SharedKeys.v26776, maskMove68), (EN.Certificate.SharedKeys.v26909, maskMove42), (EN.Certificate.SharedKeys.v26030, maskMove89), (EN.Certificate.SharedKeys.v26220, maskMove43), (EN.Certificate.SharedKeys.v26776, maskMove69), (EN.Certificate.SharedKeys.v26909, maskMove44), (EN.Certificate.SharedKeys.v30326, maskMove83), (EN.Certificate.SharedKeys.v30369, maskMove45), (EN.Certificate.SharedKeys.v30778, maskMove70), (EN.Certificate.SharedKeys.v30830, maskMove46), (EN.Certificate.SharedKeys.v31637, maskMove90), (EN.Certificate.SharedKeys.v31676, maskMove55), (EN.Certificate.SharedKeys.v31678, maskMove75), (EN.Certificate.SharedKeys.v31718, maskMove56), (EN.Certificate.SharedKeys.v31751, maskMove86), (EN.Certificate.SharedKeys.v31814, maskMove57), (EN.Certificate.SharedKeys.v31817, maskMove76), (EN.Certificate.SharedKeys.v31880, maskMove58), (EN.Certificate.SharedKeys.v31751, maskMove91), (EN.Certificate.SharedKeys.v31814, maskMove59), (EN.Certificate.SharedKeys.v31817, maskMove77), (EN.Certificate.SharedKeys.v31880, maskMove60), (EN.Certificate.SharedKeys.v31916, maskMove87), (EN.Certificate.SharedKeys.v31968, maskMove61), (EN.Certificate.SharedKeys.v31970, maskMove78), (EN.Certificate.SharedKeys.v32019, maskMove62)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex4 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨759, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (339175) 33554432, #[(⟨6, 759, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39534, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43895, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48045, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48629, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48629, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48631, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48636, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05896, maskMove30), (EN.Certificate.SharedKeys.v21961, maskMove92), (EN.Certificate.SharedKeys.v24296, maskMove47), (EN.Certificate.SharedKeys.v22400, maskMove71), (EN.Certificate.SharedKeys.v24370, maskMove48), (EN.Certificate.SharedKeys.v26032, maskMove84), (EN.Certificate.SharedKeys.v26780, maskMove49), (EN.Certificate.SharedKeys.v26222, maskMove72), (EN.Certificate.SharedKeys.v26913, maskMove50), (EN.Certificate.SharedKeys.v26032, maskMove93), (EN.Certificate.SharedKeys.v26780, maskMove51), (EN.Certificate.SharedKeys.v26222, maskMove73), (EN.Certificate.SharedKeys.v26913, maskMove52), (EN.Certificate.SharedKeys.v30328, maskMove85), (EN.Certificate.SharedKeys.v30781, maskMove53), (EN.Certificate.SharedKeys.v30371, maskMove74), (EN.Certificate.SharedKeys.v30833, maskMove54), (EN.Certificate.SharedKeys.v31637, maskMove90), (EN.Certificate.SharedKeys.v31676, maskMove55), (EN.Certificate.SharedKeys.v31678, maskMove75), (EN.Certificate.SharedKeys.v31718, maskMove56), (EN.Certificate.SharedKeys.v31751, maskMove86), (EN.Certificate.SharedKeys.v31814, maskMove57), (EN.Certificate.SharedKeys.v31817, maskMove76), (EN.Certificate.SharedKeys.v31880, maskMove58), (EN.Certificate.SharedKeys.v31751, maskMove91), (EN.Certificate.SharedKeys.v31814, maskMove59), (EN.Certificate.SharedKeys.v31817, maskMove77), (EN.Certificate.SharedKeys.v31880, maskMove60), (EN.Certificate.SharedKeys.v31916, maskMove87), (EN.Certificate.SharedKeys.v31968, maskMove61), (EN.Certificate.SharedKeys.v31970, maskMove78), (EN.Certificate.SharedKeys.v32019, maskMove62)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex5 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 2 ⟨63, (0, 1), (2, 3), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (144357) 67108864, #[(⟨4, 63, 0, 5, #[0, 0, 1, 1]⟩, 1), (⟨4, 63, 0, 5, #[0, 0, 1, 2]⟩, -1), (⟨5, 191, 0, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 5, #[0, 1, 0, 1, 0]⟩, -2), (⟨5, 511, 0, 7, #[1, 1, 0, 0, 0]⟩, -2), (⟨5, 511, 0, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 1023, 0, 7, #[0, 0, 1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00722, maskMove94), (EN.Certificate.SharedKeys.v02359, maskMove95), (EN.Certificate.SharedKeys.v03418, maskMove96), (EN.Certificate.SharedKeys.v03418, maskMove97), (EN.Certificate.SharedKeys.v03694, maskMove98), (EN.Certificate.SharedKeys.v03334, maskMove99), (EN.Certificate.SharedKeys.v03701, maskMove100), (EN.Certificate.SharedKeys.v03701, maskMove101), (EN.Certificate.SharedKeys.v03785, maskMove102)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (144357) 67108864, #[(⟨4, 63, 0, 5, #[0, 0, 1, 1]⟩, 1), (⟨4, 63, 0, 5, #[0, 0, 1, 2]⟩, -1), (⟨5, 191, 0, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 5, #[0, 1, 0, 1, 0]⟩, -2), (⟨5, 511, 0, 7, #[1, 1, 0, 0, 0]⟩, -2), (⟨5, 511, 0, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 1023, 0, 7, #[0, 0, 1, 1, 0]⟩, -1)]⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  replayPatternAt 2 ⟨63, (0, 1), (2, 3), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (281373) 33554432, #[(⟨4, 63, 0, 5, #[0, 0, 1, 1]⟩, 1), (⟨4, 63, 0, 5, #[0, 1, 1, 1]⟩, -1), (⟨5, 191, 0, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 255, 1, 5, #[0, 1, 0, 1, 0]⟩, -2), (⟨5, 511, 0, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 511, 0, 7, #[0, 0, 1, 1, 0]⟩, -2), (⟨5, 1023, 0, 7, #[0, 0, 1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00725, maskMove103), (EN.Certificate.SharedKeys.v02351, maskMove0), (EN.Certificate.SharedKeys.v03329, maskMove104), (EN.Certificate.SharedKeys.v03418, maskMove96), (EN.Certificate.SharedKeys.v03694, maskMove98), (EN.Certificate.SharedKeys.v03418, maskMove105), (EN.Certificate.SharedKeys.v03694, maskMove106), (EN.Certificate.SharedKeys.v03701, maskMove100), (EN.Certificate.SharedKeys.v03785, maskMove102)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (281373) 33554432, #[(⟨4, 63, 0, 5, #[0, 0, 1, 1]⟩, 1), (⟨4, 63, 0, 5, #[0, 1, 1, 1]⟩, -1), (⟨5, 191, 0, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 255, 1, 5, #[0, 1, 0, 1, 0]⟩, -2), (⟨5, 511, 0, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 511, 0, 7, #[0, 0, 1, 1, 0]⟩, -2), (⟨5, 1023, 0, 7, #[0, 0, 1, 1, 0]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-398949) 33554432, #[(⟨5, 191, 0, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 759, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1791, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 5879, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 6015, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 6142, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02355, maskMove0), (EN.Certificate.SharedKeys.v05904, maskMove1), (EN.Certificate.SharedKeys.v06853, maskMove2), (EN.Certificate.SharedKeys.v08961, maskMove3), (EN.Certificate.SharedKeys.v09400, maskMove4), (EN.Certificate.SharedKeys.v08961, maskMove5), (EN.Certificate.SharedKeys.v09400, maskMove6), (EN.Certificate.SharedKeys.v12172, maskMove7), (EN.Certificate.SharedKeys.v12260, maskMove8), (EN.Certificate.SharedKeys.v13054, maskMove9), (EN.Certificate.SharedKeys.v13230, maskMove10), (EN.Certificate.SharedKeys.v13892, maskMove11), (EN.Certificate.SharedKeys.v14168, maskMove12), (EN.Certificate.SharedKeys.v13892, maskMove13), (EN.Certificate.SharedKeys.v14168, maskMove14), (EN.Certificate.SharedKeys.v14371, maskMove15), (EN.Certificate.SharedKeys.v14463, maskMove16)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-1157293) 67108864, #[(⟨5, 191, 0, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1791, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1791, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5887, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6015, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 6015, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02359, maskMove0), (EN.Certificate.SharedKeys.v04667, maskMove107), (EN.Certificate.SharedKeys.v06853, maskMove2), (EN.Certificate.SharedKeys.v06893, maskMove19), (EN.Certificate.SharedKeys.v09400, maskMove4), (EN.Certificate.SharedKeys.v06893, maskMove108), (EN.Certificate.SharedKeys.v09400, maskMove6), (EN.Certificate.SharedKeys.v09422, maskMove21), (EN.Certificate.SharedKeys.v12260, maskMove8), (EN.Certificate.SharedKeys.v12495, maskMove27), (EN.Certificate.SharedKeys.v13230, maskMove10), (EN.Certificate.SharedKeys.v13277, maskMove23), (EN.Certificate.SharedKeys.v14168, maskMove12), (EN.Certificate.SharedKeys.v13277, maskMove29), (EN.Certificate.SharedKeys.v14168, maskMove14), (EN.Certificate.SharedKeys.v14198, maskMove25), (EN.Certificate.SharedKeys.v14463, maskMove16)]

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

end EN.Certificate.ReplayDegreeRows.Rows06464
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06480

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 3
  source := 191
  destination := 191
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 4
  source := 2671
  destination := 759
  witness := ⟨#[1, 3, 0, 2, 4, 5], #[2, 0, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 2687
  destination := 767
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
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
  source := 10863
  destination := 1783
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 10879
  destination := 1791
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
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
  source := 19055
  destination := 5950
  witness := ⟨#[2, 4, 0, 3, 1, 5], #[2, 4, 0, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 19071
  destination := 5951
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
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
  level := 3
  source := 191
  destination := 191
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 17007
  destination := 5873
  witness := ⟨#[1, 2, 3, 4, 0, 5], #[4, 0, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 17023
  destination := 5919
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 17263
  destination := 5950
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 17279
  destination := 5951
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 25199
  destination := 5950
  witness := ⟨#[2, 4, 3, 0, 1, 5], #[3, 4, 0, 2, 1, 5]⟩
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
  source := 25455
  destination := 6014
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 25471
  destination := 6015
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 759
  destination := 759
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 2551
  destination := 2551
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 3575
  destination := 3055
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 18935
  destination := 6895
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 19959
  destination := 7151
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 133623
  destination := 6895
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 134647
  destination := 7151
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 150007
  destination := 39663
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 151031
  destination := 39919
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 526839
  destination := 39550
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 527863
  destination := 41967
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 543223
  destination := 43895
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 544247
  destination := 44015
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 657911
  destination := 43895
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 658935
  destination := 44015
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 674295
  destination := 48047
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 675319
  destination := 48111
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1051127
  destination := 41965
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1052151
  destination := 41967
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1067511
  destination := 44013
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1068535
  destination := 44015
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1182199
  destination := 44013
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1183223
  destination := 44015
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1198583
  destination := 48109
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1199607
  destination := 48111
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1575415
  destination := 48625
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1576439
  destination := 48627
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1591799
  destination := 48629
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1592823
  destination := 48631
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1706487
  destination := 48629
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1707511
  destination := 48631
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1722871
  destination := 48637
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1723895
  destination := 48639
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 759
  destination := 759
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 18903
  destination := 6887
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 19927
  destination := 6895
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 149975
  destination := 39655
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 150999
  destination := 39663
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 543191
  destination := 43891
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 544215
  destination := 44013
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 674263
  destination := 48045
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 675287
  destination := 48109
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 1067479
  destination := 43891
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 1068503
  destination := 43895
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1198551
  destination := 48045
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1199575
  destination := 48047
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1591767
  destination := 48628
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1592791
  destination := 48629
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1722839
  destination := 48636
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1723863
  destination := 48637
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 526807
  destination := 39534
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 527831
  destination := 41965
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 657879
  destination := 43891
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 658903
  destination := 44013
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1575383
  destination := 48624
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 1576407
  destination := 48625
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 1706455
  destination := 48628
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 1707479
  destination := 48629
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 3
  source := 247
  destination := 191
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 3
  source := 255
  destination := 255
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 3
  source := 503
  destination := 255
  witness := ⟨#[2, 0, 1, 3, 4], #[1, 2, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 3
  source := 511
  destination := 511
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 3
  source := 759
  destination := 255
  witness := ⟨#[2, 0, 3, 1, 4], #[1, 3, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 3
  source := 767
  destination := 511
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 3
  source := 1015
  destination := 511
  witness := ⟨#[3, 0, 1, 2, 4], #[1, 2, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 3
  source := 1023
  destination := 1023
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 3
  source := 695
  destination := 191
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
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
  source := 951
  destination := 255
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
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
  source := 447
  destination := 255
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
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
  level := 4
  source := 2671
  destination := 759
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 4
  source := 19055
  destination := 5950
  witness := ⟨#[2, 3, 0, 4, 1, 5], #[2, 4, 0, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 4
  source := 639
  destination := 639
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 4
  source := 895
  destination := 767
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 4
  source := 8831
  destination := 767
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 4
  source := 9087
  destination := 1791
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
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
  source := 9071
  destination := 1783
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 4
  source := 17263
  destination := 5950
  witness := ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-890937) 67108864, #[(⟨5, 191, 0, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 759, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5887, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02354, maskMove0), (EN.Certificate.SharedKeys.v05932, maskMove1), (EN.Certificate.SharedKeys.v06893, maskMove2), (EN.Certificate.SharedKeys.v08961, maskMove3), (EN.Certificate.SharedKeys.v09400, maskMove4), (EN.Certificate.SharedKeys.v08985, maskMove5), (EN.Certificate.SharedKeys.v09422, maskMove6), (EN.Certificate.SharedKeys.v12172, maskMove7), (EN.Certificate.SharedKeys.v12260, maskMove8), (EN.Certificate.SharedKeys.v13096, maskMove9), (EN.Certificate.SharedKeys.v13277, maskMove10), (EN.Certificate.SharedKeys.v13892, maskMove11), (EN.Certificate.SharedKeys.v14168, maskMove12), (EN.Certificate.SharedKeys.v13922, maskMove13), (EN.Certificate.SharedKeys.v14198, maskMove14), (EN.Certificate.SharedKeys.v14371, maskMove15), (EN.Certificate.SharedKeys.v14463, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-890937) 67108864, #[(⟨5, 191, 0, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 759, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5887, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-531081) 67108864, #[(⟨5, 191, 0, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 7, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 5873, 5, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6014, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 5951, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6015, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 6014, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02353, maskMove17), (EN.Certificate.SharedKeys.v12004, maskMove18), (EN.Certificate.SharedKeys.v12495, maskMove19), (EN.Certificate.SharedKeys.v13054, maskMove20), (EN.Certificate.SharedKeys.v13230, maskMove21), (EN.Certificate.SharedKeys.v13096, maskMove9), (EN.Certificate.SharedKeys.v13277, maskMove10), (EN.Certificate.SharedKeys.v13892, maskMove11), (EN.Certificate.SharedKeys.v14168, maskMove12), (EN.Certificate.SharedKeys.v13096, maskMove22), (EN.Certificate.SharedKeys.v13277, maskMove23), (EN.Certificate.SharedKeys.v13892, maskMove24), (EN.Certificate.SharedKeys.v14168, maskMove25), (EN.Certificate.SharedKeys.v13922, maskMove13), (EN.Certificate.SharedKeys.v14198, maskMove14), (EN.Certificate.SharedKeys.v14371, maskMove15), (EN.Certificate.SharedKeys.v14463, maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨759, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-55345) 33554432, #[(⟨6, 759, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7151, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39663, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39919, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43895, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48047, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 41965, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48109, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48631, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48637, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05904, maskMove26), (EN.Certificate.SharedKeys.v16490, maskMove27), (EN.Certificate.SharedKeys.v17258, maskMove28), (EN.Certificate.SharedKeys.v18565, maskMove29), (EN.Certificate.SharedKeys.v19359, maskMove30), (EN.Certificate.SharedKeys.v18565, maskMove31), (EN.Certificate.SharedKeys.v19359, maskMove32), (EN.Certificate.SharedKeys.v22618, maskMove33), (EN.Certificate.SharedKeys.v23185, maskMove34), (EN.Certificate.SharedKeys.v22403, maskMove35), (EN.Certificate.SharedKeys.v24372, maskMove36), (EN.Certificate.SharedKeys.v26225, maskMove37), (EN.Certificate.SharedKeys.v26916, maskMove38), (EN.Certificate.SharedKeys.v26225, maskMove39), (EN.Certificate.SharedKeys.v26916, maskMove40), (EN.Certificate.SharedKeys.v30374, maskMove41), (EN.Certificate.SharedKeys.v30836, maskMove42), (EN.Certificate.SharedKeys.v24299, maskMove43), (EN.Certificate.SharedKeys.v24372, maskMove44), (EN.Certificate.SharedKeys.v26783, maskMove45), (EN.Certificate.SharedKeys.v26916, maskMove46), (EN.Certificate.SharedKeys.v26783, maskMove47), (EN.Certificate.SharedKeys.v26916, maskMove48), (EN.Certificate.SharedKeys.v30784, maskMove49), (EN.Certificate.SharedKeys.v30836, maskMove50), (EN.Certificate.SharedKeys.v31679, maskMove51), (EN.Certificate.SharedKeys.v31719, maskMove52), (EN.Certificate.SharedKeys.v31818, maskMove53), (EN.Certificate.SharedKeys.v31881, maskMove54), (EN.Certificate.SharedKeys.v31818, maskMove55), (EN.Certificate.SharedKeys.v31881, maskMove56), (EN.Certificate.SharedKeys.v31971, maskMove57), (EN.Certificate.SharedKeys.v32020, maskMove58)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨759, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-55345) 33554432, #[(⟨6, 759, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7151, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39663, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39919, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48109, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39550, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48047, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48631, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48637, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05904, maskMove26), (EN.Certificate.SharedKeys.v16490, maskMove27), (EN.Certificate.SharedKeys.v17258, maskMove28), (EN.Certificate.SharedKeys.v18565, maskMove29), (EN.Certificate.SharedKeys.v19359, maskMove30), (EN.Certificate.SharedKeys.v18565, maskMove31), (EN.Certificate.SharedKeys.v19359, maskMove32), (EN.Certificate.SharedKeys.v22618, maskMove33), (EN.Certificate.SharedKeys.v23185, maskMove34), (EN.Certificate.SharedKeys.v22403, maskMove35), (EN.Certificate.SharedKeys.v24372, maskMove36), (EN.Certificate.SharedKeys.v26225, maskMove37), (EN.Certificate.SharedKeys.v26916, maskMove38), (EN.Certificate.SharedKeys.v26225, maskMove39), (EN.Certificate.SharedKeys.v26916, maskMove40), (EN.Certificate.SharedKeys.v30374, maskMove41), (EN.Certificate.SharedKeys.v30836, maskMove42), (EN.Certificate.SharedKeys.v24299, maskMove43), (EN.Certificate.SharedKeys.v24372, maskMove44), (EN.Certificate.SharedKeys.v26783, maskMove45), (EN.Certificate.SharedKeys.v26916, maskMove46), (EN.Certificate.SharedKeys.v26783, maskMove47), (EN.Certificate.SharedKeys.v26916, maskMove48), (EN.Certificate.SharedKeys.v30784, maskMove49), (EN.Certificate.SharedKeys.v30836, maskMove50), (EN.Certificate.SharedKeys.v31679, maskMove51), (EN.Certificate.SharedKeys.v31719, maskMove52), (EN.Certificate.SharedKeys.v31818, maskMove53), (EN.Certificate.SharedKeys.v31881, maskMove54), (EN.Certificate.SharedKeys.v31818, maskMove55), (EN.Certificate.SharedKeys.v31881, maskMove56), (EN.Certificate.SharedKeys.v31971, maskMove57), (EN.Certificate.SharedKeys.v32020, maskMove58)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨759, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-1137) 2097152, #[(⟨6, 759, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6887, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7151, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39919, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43895, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48045, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48047, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48109, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48111, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48628, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48631, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48639, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05903, maskMove59), (EN.Certificate.SharedKeys.v18378, maskMove60), (EN.Certificate.SharedKeys.v18565, maskMove29), (EN.Certificate.SharedKeys.v18565, maskMove61), (EN.Certificate.SharedKeys.v19359, maskMove30), (EN.Certificate.SharedKeys.v22503, maskMove62), (EN.Certificate.SharedKeys.v22618, maskMove33), (EN.Certificate.SharedKeys.v22618, maskMove63), (EN.Certificate.SharedKeys.v23185, maskMove34), (EN.Certificate.SharedKeys.v26035, maskMove64), (EN.Certificate.SharedKeys.v26225, maskMove37), (EN.Certificate.SharedKeys.v26783, maskMove65), (EN.Certificate.SharedKeys.v26916, maskMove38), (EN.Certificate.SharedKeys.v30331, maskMove66), (EN.Certificate.SharedKeys.v30374, maskMove41), (EN.Certificate.SharedKeys.v30784, maskMove67), (EN.Certificate.SharedKeys.v30836, maskMove42), (EN.Certificate.SharedKeys.v26035, maskMove68), (EN.Certificate.SharedKeys.v26783, maskMove45), (EN.Certificate.SharedKeys.v26225, maskMove69), (EN.Certificate.SharedKeys.v26916, maskMove46), (EN.Certificate.SharedKeys.v30331, maskMove70), (EN.Certificate.SharedKeys.v30784, maskMove49), (EN.Certificate.SharedKeys.v30374, maskMove71), (EN.Certificate.SharedKeys.v30836, maskMove50), (EN.Certificate.SharedKeys.v31752, maskMove72), (EN.Certificate.SharedKeys.v31818, maskMove53), (EN.Certificate.SharedKeys.v31818, maskMove73), (EN.Certificate.SharedKeys.v31881, maskMove54), (EN.Certificate.SharedKeys.v31917, maskMove74), (EN.Certificate.SharedKeys.v31971, maskMove57), (EN.Certificate.SharedKeys.v31971, maskMove75), (EN.Certificate.SharedKeys.v32020, maskMove58)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1137) 2097152, #[(⟨6, 759, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6887, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7151, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39919, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43895, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48045, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48047, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48109, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48111, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48628, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48631, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48639, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨759, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (102359) 16777216, #[(⟨6, 759, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39534, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43895, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48045, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48627, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48629, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48631, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48636, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48639, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05902, maskMove26), (EN.Certificate.SharedKeys.v21964, maskMove76), (EN.Certificate.SharedKeys.v22403, maskMove35), (EN.Certificate.SharedKeys.v24299, maskMove77), (EN.Certificate.SharedKeys.v24372, maskMove36), (EN.Certificate.SharedKeys.v26035, maskMove64), (EN.Certificate.SharedKeys.v26225, maskMove37), (EN.Certificate.SharedKeys.v26783, maskMove65), (EN.Certificate.SharedKeys.v26916, maskMove38), (EN.Certificate.SharedKeys.v26035, maskMove78), (EN.Certificate.SharedKeys.v26225, maskMove39), (EN.Certificate.SharedKeys.v26783, maskMove79), (EN.Certificate.SharedKeys.v26916, maskMove40), (EN.Certificate.SharedKeys.v30331, maskMove66), (EN.Certificate.SharedKeys.v30374, maskMove41), (EN.Certificate.SharedKeys.v30784, maskMove67), (EN.Certificate.SharedKeys.v30836, maskMove42), (EN.Certificate.SharedKeys.v31638, maskMove80), (EN.Certificate.SharedKeys.v31679, maskMove51), (EN.Certificate.SharedKeys.v31679, maskMove81), (EN.Certificate.SharedKeys.v31719, maskMove52), (EN.Certificate.SharedKeys.v31752, maskMove72), (EN.Certificate.SharedKeys.v31818, maskMove53), (EN.Certificate.SharedKeys.v31818, maskMove73), (EN.Certificate.SharedKeys.v31881, maskMove54), (EN.Certificate.SharedKeys.v31752, maskMove82), (EN.Certificate.SharedKeys.v31818, maskMove55), (EN.Certificate.SharedKeys.v31818, maskMove83), (EN.Certificate.SharedKeys.v31881, maskMove56), (EN.Certificate.SharedKeys.v31917, maskMove74), (EN.Certificate.SharedKeys.v31971, maskMove57), (EN.Certificate.SharedKeys.v31971, maskMove75), (EN.Certificate.SharedKeys.v32020, maskMove58)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex4 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨759, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (102359) 16777216, #[(⟨6, 759, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39534, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43895, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48045, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48627, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48629, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48631, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48636, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48639, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05902, maskMove26), (EN.Certificate.SharedKeys.v21964, maskMove76), (EN.Certificate.SharedKeys.v22403, maskMove35), (EN.Certificate.SharedKeys.v24299, maskMove77), (EN.Certificate.SharedKeys.v24372, maskMove36), (EN.Certificate.SharedKeys.v26035, maskMove64), (EN.Certificate.SharedKeys.v26225, maskMove37), (EN.Certificate.SharedKeys.v26783, maskMove65), (EN.Certificate.SharedKeys.v26916, maskMove38), (EN.Certificate.SharedKeys.v26035, maskMove78), (EN.Certificate.SharedKeys.v26225, maskMove39), (EN.Certificate.SharedKeys.v26783, maskMove79), (EN.Certificate.SharedKeys.v26916, maskMove40), (EN.Certificate.SharedKeys.v30331, maskMove66), (EN.Certificate.SharedKeys.v30374, maskMove41), (EN.Certificate.SharedKeys.v30784, maskMove67), (EN.Certificate.SharedKeys.v30836, maskMove42), (EN.Certificate.SharedKeys.v31638, maskMove80), (EN.Certificate.SharedKeys.v31679, maskMove51), (EN.Certificate.SharedKeys.v31679, maskMove81), (EN.Certificate.SharedKeys.v31719, maskMove52), (EN.Certificate.SharedKeys.v31752, maskMove72), (EN.Certificate.SharedKeys.v31818, maskMove53), (EN.Certificate.SharedKeys.v31818, maskMove73), (EN.Certificate.SharedKeys.v31881, maskMove54), (EN.Certificate.SharedKeys.v31752, maskMove82), (EN.Certificate.SharedKeys.v31818, maskMove55), (EN.Certificate.SharedKeys.v31818, maskMove83), (EN.Certificate.SharedKeys.v31881, maskMove56), (EN.Certificate.SharedKeys.v31917, maskMove74), (EN.Certificate.SharedKeys.v31971, maskMove57), (EN.Certificate.SharedKeys.v31971, maskMove75), (EN.Certificate.SharedKeys.v32020, maskMove58)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex4 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 2 ⟨63, (0, 1), (0, 1), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-401101) 67108864, #[(⟨4, 63, 0, 0, #[0, 1, 0, 1]⟩, 1), (⟨4, 63, 0, 0, #[0, 2, 0, 1]⟩, -1), (⟨5, 191, 0, 0, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 0, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 511, 0, 0, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 2, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 511, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 1023, 0, 0, #[0, 1, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00688, maskMove84), (EN.Certificate.SharedKeys.v02289, maskMove85), (EN.Certificate.SharedKeys.v03283, maskMove86), (EN.Certificate.SharedKeys.v03352, maskMove87), (EN.Certificate.SharedKeys.v03649, maskMove88), (EN.Certificate.SharedKeys.v03354, maskMove89), (EN.Certificate.SharedKeys.v03650, maskMove90), (EN.Certificate.SharedKeys.v03716, maskMove91), (EN.Certificate.SharedKeys.v03764, maskMove92)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 2 ⟨63, (0, 1), (0, 1), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-582627) 67108864, #[(⟨4, 63, 0, 0, #[0, 1, 0, 1]⟩, 1), (⟨4, 63, 0, 0, #[0, 1, 0, 2]⟩, -1), (⟨5, 191, 4, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 511, 0, 0, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 255, 7, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 2, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 1023, 0, 0, #[0, 1, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00685, maskMove84), (EN.Certificate.SharedKeys.v02402, maskMove93), (EN.Certificate.SharedKeys.v03348, maskMove94), (EN.Certificate.SharedKeys.v03354, maskMove89), (EN.Certificate.SharedKeys.v03650, maskMove90), (EN.Certificate.SharedKeys.v03517, maskMove95), (EN.Certificate.SharedKeys.v03710, maskMove96), (EN.Certificate.SharedKeys.v03716, maskMove91), (EN.Certificate.SharedKeys.v03764, maskMove92)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex3 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 2 ⟨63, (0, 1), (0, 1), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-11205) 2097152, #[(⟨4, 63, 0, 0, #[0, 1, 0, 1]⟩, 1), (⟨4, 63, 0, 0, #[1, 1, 0, 1]⟩, -1), (⟨5, 191, 0, 0, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 255, 0, 0, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 511, 0, 0, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 511, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 1023, 0, 0, #[0, 1, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00691, maskMove84), (EN.Certificate.SharedKeys.v02285, maskMove17), (EN.Certificate.SharedKeys.v03283, maskMove86), (EN.Certificate.SharedKeys.v03343, maskMove97), (EN.Certificate.SharedKeys.v03649, maskMove88), (EN.Certificate.SharedKeys.v03348, maskMove94), (EN.Certificate.SharedKeys.v03650, maskMove90), (EN.Certificate.SharedKeys.v03710, maskMove96), (EN.Certificate.SharedKeys.v03764, maskMove92)]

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
  replayPatternAt 2 ⟨63, (0, 1), (0, 1), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-424091) 33554432, #[(⟨4, 63, 0, 0, #[0, 1, 0, 1]⟩, 1), (⟨4, 63, 0, 0, #[0, 1, 1, 1]⟩, -1), (⟨5, 191, 4, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 255, 1, 1, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 7, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 2, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 511, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 1023, 0, 0, #[0, 1, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00686, maskMove84), (EN.Certificate.SharedKeys.v02396, maskMove98), (EN.Certificate.SharedKeys.v03343, maskMove97), (EN.Certificate.SharedKeys.v03352, maskMove87), (EN.Certificate.SharedKeys.v03649, maskMove88), (EN.Certificate.SharedKeys.v03517, maskMove95), (EN.Certificate.SharedKeys.v03710, maskMove96), (EN.Certificate.SharedKeys.v03716, maskMove91), (EN.Certificate.SharedKeys.v03764, maskMove92)]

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
  replayPatternAt 3 ⟨191, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-298031) 67108864, #[(⟨5, 191, 4, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 191, 4, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 759, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5887, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6142, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6143, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02397, maskMove17), (EN.Certificate.SharedKeys.v05911, maskMove99), (EN.Certificate.SharedKeys.v06971, maskMove2), (EN.Certificate.SharedKeys.v09032, maskMove3), (EN.Certificate.SharedKeys.v09459, maskMove4), (EN.Certificate.SharedKeys.v09053, maskMove5), (EN.Certificate.SharedKeys.v09473, maskMove6), (EN.Certificate.SharedKeys.v12202, maskMove7), (EN.Certificate.SharedKeys.v12274, maskMove8), (EN.Certificate.SharedKeys.v13061, maskMove100), (EN.Certificate.SharedKeys.v13367, maskMove10), (EN.Certificate.SharedKeys.v14028, maskMove11), (EN.Certificate.SharedKeys.v14304, maskMove12), (EN.Certificate.SharedKeys.v14042, maskMove13), (EN.Certificate.SharedKeys.v14318, maskMove14), (EN.Certificate.SharedKeys.v14392, maskMove15), (EN.Certificate.SharedKeys.v14484, maskMove16)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨191, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-331809) 67108864, #[(⟨5, 191, 4, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 191, 4, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 639, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5887, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5919, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02402, maskMove17), (EN.Certificate.SharedKeys.v04687, maskMove101), (EN.Certificate.SharedKeys.v06970, maskMove102), (EN.Certificate.SharedKeys.v06971, maskMove2), (EN.Certificate.SharedKeys.v09459, maskMove4), (EN.Certificate.SharedKeys.v07008, maskMove103), (EN.Certificate.SharedKeys.v09471, maskMove104), (EN.Certificate.SharedKeys.v09473, maskMove6), (EN.Certificate.SharedKeys.v12274, maskMove8), (EN.Certificate.SharedKeys.v12509, maskMove19), (EN.Certificate.SharedKeys.v13366, maskMove21), (EN.Certificate.SharedKeys.v13367, maskMove10), (EN.Certificate.SharedKeys.v14304, maskMove12), (EN.Certificate.SharedKeys.v13385, maskMove23), (EN.Certificate.SharedKeys.v14316, maskMove25), (EN.Certificate.SharedKeys.v14318, maskMove14), (EN.Certificate.SharedKeys.v14484, maskMove16)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨191, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (4401) 67108864, #[(⟨5, 191, 4, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 191, 4, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 759, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5887, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02398, maskMove17), (EN.Certificate.SharedKeys.v05909, maskMove105), (EN.Certificate.SharedKeys.v06970, maskMove102), (EN.Certificate.SharedKeys.v09032, maskMove3), (EN.Certificate.SharedKeys.v09459, maskMove4), (EN.Certificate.SharedKeys.v09051, maskMove106), (EN.Certificate.SharedKeys.v09471, maskMove104), (EN.Certificate.SharedKeys.v12202, maskMove7), (EN.Certificate.SharedKeys.v12274, maskMove8), (EN.Certificate.SharedKeys.v13058, maskMove107), (EN.Certificate.SharedKeys.v13366, maskMove21), (EN.Certificate.SharedKeys.v14028, maskMove11), (EN.Certificate.SharedKeys.v14304, maskMove12), (EN.Certificate.SharedKeys.v14040, maskMove24), (EN.Certificate.SharedKeys.v14316, maskMove25), (EN.Certificate.SharedKeys.v14392, maskMove15), (EN.Certificate.SharedKeys.v14484, maskMove16)]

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

end EN.Certificate.ReplayDegreeRows.Rows06480
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06496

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
  source := 8815
  destination := 759
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 8831
  destination := 767
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 4
  source := 9071
  destination := 1783
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 4
  source := 9087
  destination := 1791
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 4
  source := 10863
  destination := 1783
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 10879
  destination := 1791
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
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
  source := 17007
  destination := 5873
  witness := ⟨#[1, 2, 3, 4, 0, 5], #[4, 0, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 17023
  destination := 5919
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 17263
  destination := 5950
  witness := ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 17279
  destination := 5951
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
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
  source := 19071
  destination := 5951
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 19311
  destination := 6014
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 19327
  destination := 6015
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 639
  destination := 639
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 895
  destination := 767
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 2687
  destination := 767
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 2943
  destination := 1791
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 11135
  destination := 5887
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 25199
  destination := 5950
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 4
  source := 879
  destination := 759
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 4
  source := 2927
  destination := 1783
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 4
  source := 2671
  destination := 759
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 4
  source := 19055
  destination := 5950
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 4
  source := 759
  destination := 759
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 2551
  destination := 2551
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 3575
  destination := 3055
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 18935
  destination := 6895
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 19959
  destination := 7151
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 133623
  destination := 6895
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 134647
  destination := 7151
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 150007
  destination := 39663
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 151031
  destination := 39919
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 526839
  destination := 39550
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 527863
  destination := 41967
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 543223
  destination := 43895
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 544247
  destination := 44015
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 657911
  destination := 43895
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 658935
  destination := 44015
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 674295
  destination := 48047
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 675319
  destination := 48111
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1051127
  destination := 41965
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1052151
  destination := 41967
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1067511
  destination := 44013
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1068535
  destination := 44015
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1182199
  destination := 44013
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1183223
  destination := 44015
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1198583
  destination := 48109
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1199607
  destination := 48111
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1575415
  destination := 48625
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1576439
  destination := 48627
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1591799
  destination := 48629
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1592823
  destination := 48631
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 1706487
  destination := 48629
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 1707511
  destination := 48631
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 1722871
  destination := 48637
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 1723895
  destination := 48639
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 3543
  destination := 2551
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 19927
  destination := 6895
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 134615
  destination := 6895
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 150999
  destination := 39663
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 527831
  destination := 41965
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 544215
  destination := 44013
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 658903
  destination := 44013
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 675287
  destination := 48109
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1052119
  destination := 39550
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1068503
  destination := 43895
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1183191
  destination := 43895
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1199575
  destination := 48047
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1576407
  destination := 48625
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 1592791
  destination := 48629
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 1707479
  destination := 48629
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 1723863
  destination := 48637
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 18903
  destination := 6887
  witness := ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 149975
  destination := 39655
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 543191
  destination := 43891
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 674263
  destination := 48045
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1067479
  destination := 43891
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 1198551
  destination := 48045
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 1591767
  destination := 48628
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 1722839
  destination := 48636
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 133591
  destination := 6887
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 657879
  destination := 43891
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 1182167
  destination := 43891
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 1706455
  destination := 48628
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 526807
  destination := 39534
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 1575383
  destination := 48624
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 1051095
  destination := 39534
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 3
  source := 255
  destination := 255
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 3
  source := 447
  destination := 255
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 3
  source := 511
  destination := 511
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 3
  source := 703
  destination := 255
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 3
  source := 767
  destination := 511
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 3
  source := 959
  destination := 511
  witness := ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 3
  source := 1023
  destination := 1023
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 3
  source := 695
  destination := 191
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 3
  source := 759
  destination := 255
  witness := ⟨#[2, 0, 3, 1, 4], #[1, 3, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 3
  source := 951
  destination := 255
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 3
  source := 1015
  destination := 511
  witness := ⟨#[3, 0, 1, 2, 4], #[1, 2, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 3
  source := 247
  destination := 191
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 3
  source := 503
  destination := 255
  witness := ⟨#[2, 0, 1, 3, 4], #[1, 2, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨191, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-174583) 16777216, #[(⟨5, 191, 4, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 191, 4, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 759, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5887, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5950, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02396, maskMove0), (EN.Certificate.SharedKeys.v05966, maskMove1), (EN.Certificate.SharedKeys.v07008, maskMove2), (EN.Certificate.SharedKeys.v09051, maskMove3), (EN.Certificate.SharedKeys.v09471, maskMove4), (EN.Certificate.SharedKeys.v09053, maskMove5), (EN.Certificate.SharedKeys.v09473, maskMove6), (EN.Certificate.SharedKeys.v12202, maskMove7), (EN.Certificate.SharedKeys.v12274, maskMove8), (EN.Certificate.SharedKeys.v13137, maskMove9), (EN.Certificate.SharedKeys.v13385, maskMove10), (EN.Certificate.SharedKeys.v14040, maskMove11), (EN.Certificate.SharedKeys.v14316, maskMove12), (EN.Certificate.SharedKeys.v14042, maskMove13), (EN.Certificate.SharedKeys.v14318, maskMove14), (EN.Certificate.SharedKeys.v14392, maskMove15), (EN.Certificate.SharedKeys.v14484, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨191, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-277499) 67108864, #[(⟨5, 191, 4, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 191, 4, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 5873, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02395, maskMove0), (EN.Certificate.SharedKeys.v12010, maskMove17), (EN.Certificate.SharedKeys.v12509, maskMove18), (EN.Certificate.SharedKeys.v13058, maskMove19), (EN.Certificate.SharedKeys.v13366, maskMove20), (EN.Certificate.SharedKeys.v13061, maskMove21), (EN.Certificate.SharedKeys.v13367, maskMove22), (EN.Certificate.SharedKeys.v14028, maskMove23), (EN.Certificate.SharedKeys.v14304, maskMove24), (EN.Certificate.SharedKeys.v13137, maskMove9), (EN.Certificate.SharedKeys.v13385, maskMove10), (EN.Certificate.SharedKeys.v14040, maskMove11), (EN.Certificate.SharedKeys.v14316, maskMove12), (EN.Certificate.SharedKeys.v14042, maskMove13), (EN.Certificate.SharedKeys.v14318, maskMove14), (EN.Certificate.SharedKeys.v14392, maskMove15), (EN.Certificate.SharedKeys.v14484, maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-185453) 16777216, #[(⟨5, 191, 0, 0, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 191, 0, 0, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 639, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5887, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5919, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02289, maskMove0), (EN.Certificate.SharedKeys.v04644, maskMove25), (EN.Certificate.SharedKeys.v06814, maskMove26), (EN.Certificate.SharedKeys.v06858, maskMove27), (EN.Certificate.SharedKeys.v09360, maskMove28), (EN.Certificate.SharedKeys.v06860, maskMove2), (EN.Certificate.SharedKeys.v09361, maskMove4), (EN.Certificate.SharedKeys.v09406, maskMove6), (EN.Certificate.SharedKeys.v12237, maskMove29), (EN.Certificate.SharedKeys.v12473, maskMove18), (EN.Certificate.SharedKeys.v13191, maskMove20), (EN.Certificate.SharedKeys.v13235, maskMove22), (EN.Certificate.SharedKeys.v14104, maskMove24), (EN.Certificate.SharedKeys.v13237, maskMove10), (EN.Certificate.SharedKeys.v14105, maskMove12), (EN.Certificate.SharedKeys.v14174, maskMove14), (EN.Certificate.SharedKeys.v14421, maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (95657) 16777216, #[(⟨5, 191, 0, 0, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 191, 0, 0, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 759, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5887, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5950, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6142, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02281, maskMove0), (EN.Certificate.SharedKeys.v05910, maskMove1), (EN.Certificate.SharedKeys.v06860, maskMove2), (EN.Certificate.SharedKeys.v08912, maskMove3), (EN.Certificate.SharedKeys.v09361, maskMove4), (EN.Certificate.SharedKeys.v08974, maskMove5), (EN.Certificate.SharedKeys.v09406, maskMove6), (EN.Certificate.SharedKeys.v12140, maskMove7), (EN.Certificate.SharedKeys.v12237, maskMove29), (EN.Certificate.SharedKeys.v13059, maskMove30), (EN.Certificate.SharedKeys.v13237, maskMove10), (EN.Certificate.SharedKeys.v13829, maskMove11), (EN.Certificate.SharedKeys.v14105, maskMove12), (EN.Certificate.SharedKeys.v13898, maskMove13), (EN.Certificate.SharedKeys.v14174, maskMove14), (EN.Certificate.SharedKeys.v14329, maskMove15), (EN.Certificate.SharedKeys.v14421, maskMove16)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (10091) 16777216, #[(⟨5, 191, 0, 0, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 191, 0, 0, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 759, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5887, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5950, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02285, maskMove0), (EN.Certificate.SharedKeys.v05886, maskMove31), (EN.Certificate.SharedKeys.v06814, maskMove26), (EN.Certificate.SharedKeys.v08911, maskMove32), (EN.Certificate.SharedKeys.v09360, maskMove28), (EN.Certificate.SharedKeys.v08912, maskMove3), (EN.Certificate.SharedKeys.v09361, maskMove4), (EN.Certificate.SharedKeys.v12140, maskMove7), (EN.Certificate.SharedKeys.v12237, maskMove29), (EN.Certificate.SharedKeys.v13032, maskMove19), (EN.Certificate.SharedKeys.v13191, maskMove20), (EN.Certificate.SharedKeys.v13828, maskMove23), (EN.Certificate.SharedKeys.v14104, maskMove24), (EN.Certificate.SharedKeys.v13829, maskMove11), (EN.Certificate.SharedKeys.v14105, maskMove12), (EN.Certificate.SharedKeys.v14329, maskMove15), (EN.Certificate.SharedKeys.v14421, maskMove16)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-961119) 33554432, #[(⟨5, 191, 0, 0, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 191, 0, 0, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 759, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5887, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5950, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02282, maskMove0), (EN.Certificate.SharedKeys.v05908, maskMove33), (EN.Certificate.SharedKeys.v06858, maskMove27), (EN.Certificate.SharedKeys.v08911, maskMove32), (EN.Certificate.SharedKeys.v09360, maskMove28), (EN.Certificate.SharedKeys.v08974, maskMove5), (EN.Certificate.SharedKeys.v09406, maskMove6), (EN.Certificate.SharedKeys.v12140, maskMove7), (EN.Certificate.SharedKeys.v12237, maskMove29), (EN.Certificate.SharedKeys.v13057, maskMove34), (EN.Certificate.SharedKeys.v13235, maskMove22), (EN.Certificate.SharedKeys.v13828, maskMove23), (EN.Certificate.SharedKeys.v14104, maskMove24), (EN.Certificate.SharedKeys.v13898, maskMove13), (EN.Certificate.SharedKeys.v14174, maskMove14), (EN.Certificate.SharedKeys.v14329, maskMove15), (EN.Certificate.SharedKeys.v14421, maskMove16)]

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
  replayPatternAt 3 ⟨191, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (150611) 67108864, #[(⟨5, 191, 0, 0, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 191, 0, 0, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 5873, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5919, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5950, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02280, maskMove0), (EN.Certificate.SharedKeys.v11984, maskMove17), (EN.Certificate.SharedKeys.v12473, maskMove18), (EN.Certificate.SharedKeys.v13032, maskMove19), (EN.Certificate.SharedKeys.v13191, maskMove20), (EN.Certificate.SharedKeys.v13057, maskMove34), (EN.Certificate.SharedKeys.v13235, maskMove22), (EN.Certificate.SharedKeys.v13828, maskMove23), (EN.Certificate.SharedKeys.v14104, maskMove24), (EN.Certificate.SharedKeys.v13059, maskMove30), (EN.Certificate.SharedKeys.v13237, maskMove10), (EN.Certificate.SharedKeys.v13829, maskMove11), (EN.Certificate.SharedKeys.v14105, maskMove12), (EN.Certificate.SharedKeys.v13898, maskMove13), (EN.Certificate.SharedKeys.v14174, maskMove14), (EN.Certificate.SharedKeys.v14329, maskMove15), (EN.Certificate.SharedKeys.v14421, maskMove16)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨759, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (8653) 67108864, #[(⟨6, 759, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39919, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05911, maskMove35), (EN.Certificate.SharedKeys.v16491, maskMove36), (EN.Certificate.SharedKeys.v17259, maskMove37), (EN.Certificate.SharedKeys.v18567, maskMove38), (EN.Certificate.SharedKeys.v19360, maskMove39), (EN.Certificate.SharedKeys.v18576, maskMove40), (EN.Certificate.SharedKeys.v19367, maskMove41), (EN.Certificate.SharedKeys.v22620, maskMove42), (EN.Certificate.SharedKeys.v23186, maskMove43), (EN.Certificate.SharedKeys.v22404, maskMove44), (EN.Certificate.SharedKeys.v24381, maskMove45), (EN.Certificate.SharedKeys.v26227, maskMove46), (EN.Certificate.SharedKeys.v26928, maskMove47), (EN.Certificate.SharedKeys.v26246, maskMove48), (EN.Certificate.SharedKeys.v26938, maskMove49), (EN.Certificate.SharedKeys.v30375, maskMove50), (EN.Certificate.SharedKeys.v30837, maskMove51), (EN.Certificate.SharedKeys.v24318, maskMove52), (EN.Certificate.SharedKeys.v24401, maskMove53), (EN.Certificate.SharedKeys.v26818, maskMove54), (EN.Certificate.SharedKeys.v26962, maskMove55), (EN.Certificate.SharedKeys.v26824, maskMove56), (EN.Certificate.SharedKeys.v26968, maskMove57), (EN.Certificate.SharedKeys.v30809, maskMove58), (EN.Certificate.SharedKeys.v30854, maskMove59), (EN.Certificate.SharedKeys.v31680, maskMove60), (EN.Certificate.SharedKeys.v31720, maskMove61), (EN.Certificate.SharedKeys.v31819, maskMove62), (EN.Certificate.SharedKeys.v31882, maskMove63), (EN.Certificate.SharedKeys.v31826, maskMove64), (EN.Certificate.SharedKeys.v31889, maskMove65), (EN.Certificate.SharedKeys.v31972, maskMove66), (EN.Certificate.SharedKeys.v32021, maskMove67)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨759, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (26597) 4194304, #[(⟨6, 759, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39919, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05910, maskMove35), (EN.Certificate.SharedKeys.v16503, maskMove68), (EN.Certificate.SharedKeys.v17259, maskMove37), (EN.Certificate.SharedKeys.v18597, maskMove69), (EN.Certificate.SharedKeys.v19360, maskMove39), (EN.Certificate.SharedKeys.v18602, maskMove70), (EN.Certificate.SharedKeys.v19367, maskMove41), (EN.Certificate.SharedKeys.v22641, maskMove71), (EN.Certificate.SharedKeys.v23186, maskMove43), (EN.Certificate.SharedKeys.v24300, maskMove72), (EN.Certificate.SharedKeys.v24381, maskMove45), (EN.Certificate.SharedKeys.v26784, maskMove73), (EN.Certificate.SharedKeys.v26928, maskMove47), (EN.Certificate.SharedKeys.v26794, maskMove74), (EN.Certificate.SharedKeys.v26938, maskMove49), (EN.Certificate.SharedKeys.v30785, maskMove75), (EN.Certificate.SharedKeys.v30837, maskMove51), (EN.Certificate.SharedKeys.v22431, maskMove76), (EN.Certificate.SharedKeys.v24401, maskMove53), (EN.Certificate.SharedKeys.v26261, maskMove77), (EN.Certificate.SharedKeys.v26962, maskMove55), (EN.Certificate.SharedKeys.v26272, maskMove78), (EN.Certificate.SharedKeys.v26968, maskMove57), (EN.Certificate.SharedKeys.v30386, maskMove79), (EN.Certificate.SharedKeys.v30854, maskMove59), (EN.Certificate.SharedKeys.v31691, maskMove80), (EN.Certificate.SharedKeys.v31720, maskMove61), (EN.Certificate.SharedKeys.v31837, maskMove81), (EN.Certificate.SharedKeys.v31882, maskMove63), (EN.Certificate.SharedKeys.v31841, maskMove82), (EN.Certificate.SharedKeys.v31889, maskMove65), (EN.Certificate.SharedKeys.v31983, maskMove83), (EN.Certificate.SharedKeys.v32021, maskMove67)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨759, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (274625) 67108864, #[(⟨6, 759, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6887, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39919, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05909, maskMove35), (EN.Certificate.SharedKeys.v18374, maskMove84), (EN.Certificate.SharedKeys.v18567, maskMove38), (EN.Certificate.SharedKeys.v18597, maskMove69), (EN.Certificate.SharedKeys.v19360, maskMove39), (EN.Certificate.SharedKeys.v22505, maskMove85), (EN.Certificate.SharedKeys.v22620, maskMove42), (EN.Certificate.SharedKeys.v22641, maskMove71), (EN.Certificate.SharedKeys.v23186, maskMove43), (EN.Certificate.SharedKeys.v26027, maskMove86), (EN.Certificate.SharedKeys.v26227, maskMove46), (EN.Certificate.SharedKeys.v26784, maskMove73), (EN.Certificate.SharedKeys.v26928, maskMove47), (EN.Certificate.SharedKeys.v30332, maskMove87), (EN.Certificate.SharedKeys.v30375, maskMove50), (EN.Certificate.SharedKeys.v30785, maskMove75), (EN.Certificate.SharedKeys.v30837, maskMove51), (EN.Certificate.SharedKeys.v26048, maskMove88), (EN.Certificate.SharedKeys.v26818, maskMove54), (EN.Certificate.SharedKeys.v26261, maskMove77), (EN.Certificate.SharedKeys.v26962, maskMove55), (EN.Certificate.SharedKeys.v30348, maskMove89), (EN.Certificate.SharedKeys.v30809, maskMove58), (EN.Certificate.SharedKeys.v30386, maskMove79), (EN.Certificate.SharedKeys.v30854, maskMove59), (EN.Certificate.SharedKeys.v31753, maskMove90), (EN.Certificate.SharedKeys.v31819, maskMove62), (EN.Certificate.SharedKeys.v31837, maskMove81), (EN.Certificate.SharedKeys.v31882, maskMove63), (EN.Certificate.SharedKeys.v31918, maskMove91), (EN.Certificate.SharedKeys.v31972, maskMove66), (EN.Certificate.SharedKeys.v31983, maskMove83), (EN.Certificate.SharedKeys.v32021, maskMove67)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex2 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨759, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-124359) 33554432, #[(⟨6, 759, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6887, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39919, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05908, maskMove35), (EN.Certificate.SharedKeys.v18380, maskMove92), (EN.Certificate.SharedKeys.v18576, maskMove40), (EN.Certificate.SharedKeys.v18602, maskMove70), (EN.Certificate.SharedKeys.v19367, maskMove41), (EN.Certificate.SharedKeys.v22505, maskMove85), (EN.Certificate.SharedKeys.v22620, maskMove42), (EN.Certificate.SharedKeys.v22641, maskMove71), (EN.Certificate.SharedKeys.v23186, maskMove43), (EN.Certificate.SharedKeys.v26037, maskMove93), (EN.Certificate.SharedKeys.v26246, maskMove48), (EN.Certificate.SharedKeys.v26794, maskMove74), (EN.Certificate.SharedKeys.v26938, maskMove49), (EN.Certificate.SharedKeys.v30332, maskMove87), (EN.Certificate.SharedKeys.v30375, maskMove50), (EN.Certificate.SharedKeys.v30785, maskMove75), (EN.Certificate.SharedKeys.v30837, maskMove51), (EN.Certificate.SharedKeys.v26057, maskMove94), (EN.Certificate.SharedKeys.v26824, maskMove56), (EN.Certificate.SharedKeys.v26272, maskMove78), (EN.Certificate.SharedKeys.v26968, maskMove57), (EN.Certificate.SharedKeys.v30348, maskMove89), (EN.Certificate.SharedKeys.v30809, maskMove58), (EN.Certificate.SharedKeys.v30386, maskMove79), (EN.Certificate.SharedKeys.v30854, maskMove59), (EN.Certificate.SharedKeys.v31760, maskMove95), (EN.Certificate.SharedKeys.v31826, maskMove64), (EN.Certificate.SharedKeys.v31841, maskMove82), (EN.Certificate.SharedKeys.v31889, maskMove65), (EN.Certificate.SharedKeys.v31918, maskMove91), (EN.Certificate.SharedKeys.v31972, maskMove66), (EN.Certificate.SharedKeys.v31983, maskMove83), (EN.Certificate.SharedKeys.v32021, maskMove67)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex3 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨759, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-43951) 67108864, #[(⟨6, 759, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39534, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05907, maskMove35), (EN.Certificate.SharedKeys.v21965, maskMove96), (EN.Certificate.SharedKeys.v22404, maskMove44), (EN.Certificate.SharedKeys.v24300, maskMove72), (EN.Certificate.SharedKeys.v24381, maskMove45), (EN.Certificate.SharedKeys.v26027, maskMove86), (EN.Certificate.SharedKeys.v26227, maskMove46), (EN.Certificate.SharedKeys.v26784, maskMove73), (EN.Certificate.SharedKeys.v26928, maskMove47), (EN.Certificate.SharedKeys.v26037, maskMove93), (EN.Certificate.SharedKeys.v26246, maskMove48), (EN.Certificate.SharedKeys.v26794, maskMove74), (EN.Certificate.SharedKeys.v26938, maskMove49), (EN.Certificate.SharedKeys.v30332, maskMove87), (EN.Certificate.SharedKeys.v30375, maskMove50), (EN.Certificate.SharedKeys.v30785, maskMove75), (EN.Certificate.SharedKeys.v30837, maskMove51), (EN.Certificate.SharedKeys.v31639, maskMove97), (EN.Certificate.SharedKeys.v31680, maskMove60), (EN.Certificate.SharedKeys.v31691, maskMove80), (EN.Certificate.SharedKeys.v31720, maskMove61), (EN.Certificate.SharedKeys.v31753, maskMove90), (EN.Certificate.SharedKeys.v31819, maskMove62), (EN.Certificate.SharedKeys.v31837, maskMove81), (EN.Certificate.SharedKeys.v31882, maskMove63), (EN.Certificate.SharedKeys.v31760, maskMove95), (EN.Certificate.SharedKeys.v31826, maskMove64), (EN.Certificate.SharedKeys.v31841, maskMove82), (EN.Certificate.SharedKeys.v31889, maskMove65), (EN.Certificate.SharedKeys.v31918, maskMove91), (EN.Certificate.SharedKeys.v31972, maskMove66), (EN.Certificate.SharedKeys.v31983, maskMove83), (EN.Certificate.SharedKeys.v32021, maskMove67)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex4 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨759, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-417579) 33554432, #[(⟨6, 759, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39534, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05906, maskMove35), (EN.Certificate.SharedKeys.v21985, maskMove98), (EN.Certificate.SharedKeys.v24318, maskMove52), (EN.Certificate.SharedKeys.v22431, maskMove76), (EN.Certificate.SharedKeys.v24401, maskMove53), (EN.Certificate.SharedKeys.v26048, maskMove88), (EN.Certificate.SharedKeys.v26818, maskMove54), (EN.Certificate.SharedKeys.v26261, maskMove77), (EN.Certificate.SharedKeys.v26962, maskMove55), (EN.Certificate.SharedKeys.v26057, maskMove94), (EN.Certificate.SharedKeys.v26824, maskMove56), (EN.Certificate.SharedKeys.v26272, maskMove78), (EN.Certificate.SharedKeys.v26968, maskMove57), (EN.Certificate.SharedKeys.v30348, maskMove89), (EN.Certificate.SharedKeys.v30809, maskMove58), (EN.Certificate.SharedKeys.v30386, maskMove79), (EN.Certificate.SharedKeys.v30854, maskMove59), (EN.Certificate.SharedKeys.v31639, maskMove97), (EN.Certificate.SharedKeys.v31680, maskMove60), (EN.Certificate.SharedKeys.v31691, maskMove80), (EN.Certificate.SharedKeys.v31720, maskMove61), (EN.Certificate.SharedKeys.v31753, maskMove90), (EN.Certificate.SharedKeys.v31819, maskMove62), (EN.Certificate.SharedKeys.v31837, maskMove81), (EN.Certificate.SharedKeys.v31882, maskMove63), (EN.Certificate.SharedKeys.v31760, maskMove95), (EN.Certificate.SharedKeys.v31826, maskMove64), (EN.Certificate.SharedKeys.v31841, maskMove82), (EN.Certificate.SharedKeys.v31889, maskMove65), (EN.Certificate.SharedKeys.v31918, maskMove91), (EN.Certificate.SharedKeys.v31972, maskMove66), (EN.Certificate.SharedKeys.v31983, maskMove83), (EN.Certificate.SharedKeys.v32021, maskMove67)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex5 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 2 ⟨63, (0, 1), (0, 2), #[1, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-25223) 67108864, #[(⟨4, 63, 0, 1, #[1, 0, 0, 1]⟩, 1), (⟨4, 63, 0, 1, #[2, 0, 0, 1]⟩, -1), (⟨5, 191, 0, 1, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[1, 0, 0, 1, 0]⟩, -2), (⟨5, 511, 0, 2, #[1, 0, 1, 0, 0]⟩, -2), (⟨5, 511, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 1023, 0, 1, #[1, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00714, maskMove99), (EN.Certificate.SharedKeys.v02305, maskMove0), (EN.Certificate.SharedKeys.v03303, maskMove100), (EN.Certificate.SharedKeys.v03303, maskMove101), (EN.Certificate.SharedKeys.v03662, maskMove102), (EN.Certificate.SharedKeys.v03370, maskMove103), (EN.Certificate.SharedKeys.v03683, maskMove104), (EN.Certificate.SharedKeys.v03683, maskMove105), (EN.Certificate.SharedKeys.v03776, maskMove106)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 2 ⟨63, (0, 1), (0, 2), #[1, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-518947) 33554432, #[(⟨4, 63, 0, 1, #[1, 0, 0, 1]⟩, 1), (⟨4, 63, 0, 1, #[1, 0, 0, 2]⟩, -1), (⟨5, 191, 4, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 1, 1, 0, 0]⟩, -2), (⟨5, 511, 0, 2, #[1, 0, 1, 0, 0]⟩, -2), (⟨5, 511, 2, 5, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 1023, 0, 1, #[1, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00708, maskMove99), (EN.Certificate.SharedKeys.v02418, maskMove107), (EN.Certificate.SharedKeys.v03370, maskMove103), (EN.Certificate.SharedKeys.v03456, maskMove108), (EN.Certificate.SharedKeys.v03683, maskMove104), (EN.Certificate.SharedKeys.v03456, maskMove109), (EN.Certificate.SharedKeys.v03683, maskMove105), (EN.Certificate.SharedKeys.v03738, maskMove110), (EN.Certificate.SharedKeys.v03776, maskMove106)]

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
  replayPatternAt 2 ⟨63, (0, 1), (0, 2), #[1, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-1868219) 67108864, #[(⟨4, 63, 0, 1, #[1, 0, 0, 1]⟩, 1), (⟨4, 63, 0, 1, #[1, 0, 1, 1]⟩, -1), (⟨5, 191, 0, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 255, 0, 1, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 511, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 2, 5, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 1023, 0, 1, #[1, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00710, maskMove111), (EN.Certificate.SharedKeys.v02336, maskMove112), (EN.Certificate.SharedKeys.v03303, maskMove100), (EN.Certificate.SharedKeys.v03401, maskMove113), (EN.Certificate.SharedKeys.v03662, maskMove102), (EN.Certificate.SharedKeys.v03456, maskMove108), (EN.Certificate.SharedKeys.v03683, maskMove104), (EN.Certificate.SharedKeys.v03738, maskMove110), (EN.Certificate.SharedKeys.v03776, maskMove106)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06496
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06512

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 3
  source := 247
  destination := 191
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 3
  source := 255
  destination := 255
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 3
  source := 503
  destination := 255
  witness := ⟨#[2, 0, 1, 3, 4], #[1, 2, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 3
  source := 511
  destination := 511
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 3
  source := 759
  destination := 255
  witness := ⟨#[2, 0, 3, 1, 4], #[1, 3, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 3
  source := 767
  destination := 511
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 3
  source := 1015
  destination := 511
  witness := ⟨#[3, 0, 1, 2, 4], #[1, 2, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 3
  source := 1023
  destination := 1023
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 3
  source := 191
  destination := 191
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 879
  destination := 759
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 895
  destination := 767
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 2927
  destination := 1783
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 4
  source := 2943
  destination := 1791
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 9071
  destination := 1783
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 4
  source := 9087
  destination := 1791
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 11119
  destination := 5879
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 4
  source := 11135
  destination := 5887
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 17263
  destination := 5950
  witness := ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 17279
  destination := 5951
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 19311
  destination := 6014
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 19327
  destination := 6015
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 25455
  destination := 6014
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 25471
  destination := 6015
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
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
  source := 27519
  destination := 6143
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 639
  destination := 639
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 2687
  destination := 767
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 8831
  destination := 767
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 10879
  destination := 1791
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 17023
  destination := 5919
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 4
  source := 19071
  destination := 5951
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 4
  source := 25215
  destination := 5951
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 4
  source := 27263
  destination := 6015
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 3
  source := 191
  destination := 191
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 4
  source := 2671
  destination := 759
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 4
  source := 10863
  destination := 1783
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 4
  source := 19055
  destination := 5950
  witness := ⟨#[2, 3, 0, 4, 1, 5], #[2, 4, 0, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 4
  source := 27247
  destination := 6014
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 4
  source := 17007
  destination := 5873
  witness := ⟨#[1, 2, 3, 4, 0, 5], #[4, 0, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 4
  source := 25199
  destination := 5950
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 4
  source := 2943
  destination := 1791
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 4
  source := 11135
  destination := 5887
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 4
  source := 8815
  destination := 759
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 4
  source := 25199
  destination := 5950
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 3
  source := 191
  destination := 191
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 4
  source := 879
  destination := 759
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 4
  source := 17263
  destination := 5950
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 4
  source := 19055
  destination := 5950
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 4
  source := 759
  destination := 759
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 2551
  destination := 2551
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 3575
  destination := 3055
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 18935
  destination := 6895
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 19959
  destination := 7151
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 133623
  destination := 6895
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 134647
  destination := 7151
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 150007
  destination := 39663
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 151031
  destination := 39919
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 526839
  destination := 39550
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 527863
  destination := 41967
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 543223
  destination := 43895
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 544247
  destination := 44015
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 657911
  destination := 43895
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 658935
  destination := 44015
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 674295
  destination := 48047
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 675319
  destination := 48111
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 1051127
  destination := 41965
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 1052151
  destination := 41967
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 1067511
  destination := 44013
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 1068535
  destination := 44015
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1182199
  destination := 44013
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1183223
  destination := 44015
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1198583
  destination := 48109
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1199607
  destination := 48111
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1575415
  destination := 48625
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1576439
  destination := 48627
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1591799
  destination := 48629
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1592823
  destination := 48631
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1706487
  destination := 48629
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1707511
  destination := 48631
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1722871
  destination := 48637
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 1723895
  destination := 48639
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 3543
  destination := 2551
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 19927
  destination := 6895
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 134615
  destination := 6895
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 150999
  destination := 39663
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 527831
  destination := 41965
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 544215
  destination := 44013
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 658903
  destination := 44013
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 675287
  destination := 48109
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 1052119
  destination := 39550
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 1068503
  destination := 43895
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 1183191
  destination := 43895
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 1199575
  destination := 48047
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 1576407
  destination := 48625
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 1592791
  destination := 48629
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 1707479
  destination := 48629
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 1723863
  destination := 48637
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 759
  destination := 759
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 18903
  destination := 6887
  witness := ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 149975
  destination := 39655
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 5
  source := 543191
  destination := 43891
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 5
  source := 674263
  destination := 48045
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 5
  source := 1067479
  destination := 43891
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 5
  source := 1198551
  destination := 48045
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 5
  source := 1591767
  destination := 48628
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 5
  source := 1722839
  destination := 48636
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 5
  source := 526807
  destination := 39534
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 5
  source := 657879
  destination := 43891
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 5
  source := 1575383
  destination := 48624
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 5
  source := 1706455
  destination := 48628
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 2 ⟨63, (0, 1), (0, 2), #[1, 0, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-1868219) 67108864, #[(⟨4, 63, 0, 1, #[1, 0, 0, 1]⟩, 1), (⟨4, 63, 0, 1, #[1, 0, 1, 1]⟩, -1), (⟨5, 191, 0, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 255, 0, 1, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 511, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 511, 2, 5, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 1023, 0, 1, #[1, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00710, maskMove0), (EN.Certificate.SharedKeys.v02336, maskMove1), (EN.Certificate.SharedKeys.v03303, maskMove2), (EN.Certificate.SharedKeys.v03401, maskMove3), (EN.Certificate.SharedKeys.v03662, maskMove4), (EN.Certificate.SharedKeys.v03456, maskMove5), (EN.Certificate.SharedKeys.v03683, maskMove6), (EN.Certificate.SharedKeys.v03738, maskMove7), (EN.Certificate.SharedKeys.v03776, maskMove8)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨191, (1, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-404519) 33554432, #[(⟨5, 191, 4, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 191, 4, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 759, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1791, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 5879, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 6015, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 6142, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6143, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02414, maskMove9), (EN.Certificate.SharedKeys.v05917, maskMove10), (EN.Certificate.SharedKeys.v06977, maskMove11), (EN.Certificate.SharedKeys.v09039, maskMove12), (EN.Certificate.SharedKeys.v09466, maskMove13), (EN.Certificate.SharedKeys.v09039, maskMove14), (EN.Certificate.SharedKeys.v09466, maskMove15), (EN.Certificate.SharedKeys.v12208, maskMove16), (EN.Certificate.SharedKeys.v12280, maskMove17), (EN.Certificate.SharedKeys.v13067, maskMove18), (EN.Certificate.SharedKeys.v13373, maskMove19), (EN.Certificate.SharedKeys.v14035, maskMove20), (EN.Certificate.SharedKeys.v14311, maskMove21), (EN.Certificate.SharedKeys.v14035, maskMove22), (EN.Certificate.SharedKeys.v14311, maskMove23), (EN.Certificate.SharedKeys.v14397, maskMove24), (EN.Certificate.SharedKeys.v14489, maskMove25)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨191, (1, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-868027) 67108864, #[(⟨5, 191, 4, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 191, 4, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 639, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1791, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 1791, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5887, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 12, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6015, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 6015, 10, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02418, maskMove9), (EN.Certificate.SharedKeys.v04692, maskMove26), (EN.Certificate.SharedKeys.v06977, maskMove11), (EN.Certificate.SharedKeys.v06990, maskMove27), (EN.Certificate.SharedKeys.v09466, maskMove13), (EN.Certificate.SharedKeys.v06990, maskMove28), (EN.Certificate.SharedKeys.v09466, maskMove15), (EN.Certificate.SharedKeys.v09484, maskMove29), (EN.Certificate.SharedKeys.v12280, maskMove17), (EN.Certificate.SharedKeys.v12514, maskMove30), (EN.Certificate.SharedKeys.v13373, maskMove19), (EN.Certificate.SharedKeys.v13379, maskMove31), (EN.Certificate.SharedKeys.v14311, maskMove21), (EN.Certificate.SharedKeys.v13379, maskMove32), (EN.Certificate.SharedKeys.v14311, maskMove23), (EN.Certificate.SharedKeys.v14323, maskMove33), (EN.Certificate.SharedKeys.v14489, maskMove25)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨191, (1, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-531913) 67108864, #[(⟨5, 191, 4, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 191, 4, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 759, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5887, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 10, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02413, maskMove34), (EN.Certificate.SharedKeys.v05945, maskMove35), (EN.Certificate.SharedKeys.v06990, maskMove27), (EN.Certificate.SharedKeys.v09039, maskMove12), (EN.Certificate.SharedKeys.v09466, maskMove13), (EN.Certificate.SharedKeys.v09065, maskMove36), (EN.Certificate.SharedKeys.v09484, maskMove29), (EN.Certificate.SharedKeys.v12208, maskMove16), (EN.Certificate.SharedKeys.v12280, maskMove17), (EN.Certificate.SharedKeys.v13101, maskMove37), (EN.Certificate.SharedKeys.v13379, maskMove31), (EN.Certificate.SharedKeys.v14035, maskMove20), (EN.Certificate.SharedKeys.v14311, maskMove21), (EN.Certificate.SharedKeys.v14047, maskMove38), (EN.Certificate.SharedKeys.v14323, maskMove33), (EN.Certificate.SharedKeys.v14397, maskMove24), (EN.Certificate.SharedKeys.v14489, maskMove25)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-531913) 67108864, #[(⟨5, 191, 4, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 191, 4, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 759, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5887, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 10, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨191, (1, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-1731909) 67108864, #[(⟨5, 191, 4, 5, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 191, 4, 5, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 5873, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6014, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 5951, 9, 12, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6015, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 6014, 10, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02412, maskMove9), (EN.Certificate.SharedKeys.v12016, maskMove39), (EN.Certificate.SharedKeys.v12514, maskMove30), (EN.Certificate.SharedKeys.v13067, maskMove18), (EN.Certificate.SharedKeys.v13373, maskMove19), (EN.Certificate.SharedKeys.v13101, maskMove37), (EN.Certificate.SharedKeys.v13379, maskMove31), (EN.Certificate.SharedKeys.v14035, maskMove20), (EN.Certificate.SharedKeys.v14311, maskMove21), (EN.Certificate.SharedKeys.v13101, maskMove40), (EN.Certificate.SharedKeys.v13379, maskMove32), (EN.Certificate.SharedKeys.v14035, maskMove22), (EN.Certificate.SharedKeys.v14311, maskMove23), (EN.Certificate.SharedKeys.v14047, maskMove38), (EN.Certificate.SharedKeys.v14323, maskMove33), (EN.Certificate.SharedKeys.v14397, maskMove24), (EN.Certificate.SharedKeys.v14489, maskMove25)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (0, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1147361) 67108864, #[(⟨5, 191, 0, 1, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 191, 0, 1, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 639, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1791, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1791, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5887, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5919, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6015, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6015, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02305, maskMove9), (EN.Certificate.SharedKeys.v04649, maskMove26), (EN.Certificate.SharedKeys.v06820, maskMove11), (EN.Certificate.SharedKeys.v06820, maskMove27), (EN.Certificate.SharedKeys.v09366, maskMove41), (EN.Certificate.SharedKeys.v06866, maskMove28), (EN.Certificate.SharedKeys.v09373, maskMove15), (EN.Certificate.SharedKeys.v09373, maskMove29), (EN.Certificate.SharedKeys.v12242, maskMove42), (EN.Certificate.SharedKeys.v12478, maskMove30), (EN.Certificate.SharedKeys.v13197, maskMove19), (EN.Certificate.SharedKeys.v13197, maskMove31), (EN.Certificate.SharedKeys.v14111, maskMove21), (EN.Certificate.SharedKeys.v13243, maskMove32), (EN.Certificate.SharedKeys.v14118, maskMove23), (EN.Certificate.SharedKeys.v14118, maskMove33), (EN.Certificate.SharedKeys.v14427, maskMove25)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (0, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-268879) 67108864, #[(⟨5, 191, 0, 1, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 191, 0, 1, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 759, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1791, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 5879, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5887, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5950, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6015, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6142, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02297, maskMove9), (EN.Certificate.SharedKeys.v05916, maskMove43), (EN.Certificate.SharedKeys.v06866, maskMove28), (EN.Certificate.SharedKeys.v08925, maskMove14), (EN.Certificate.SharedKeys.v09373, maskMove15), (EN.Certificate.SharedKeys.v08925, maskMove36), (EN.Certificate.SharedKeys.v09373, maskMove29), (EN.Certificate.SharedKeys.v12146, maskMove16), (EN.Certificate.SharedKeys.v12242, maskMove42), (EN.Certificate.SharedKeys.v13065, maskMove44), (EN.Certificate.SharedKeys.v13243, maskMove32), (EN.Certificate.SharedKeys.v13842, maskMove22), (EN.Certificate.SharedKeys.v14118, maskMove23), (EN.Certificate.SharedKeys.v13842, maskMove38), (EN.Certificate.SharedKeys.v14118, maskMove33), (EN.Certificate.SharedKeys.v14335, maskMove24), (EN.Certificate.SharedKeys.v14427, maskMove25)]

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
  replayPatternAt 3 ⟨191, (0, 1), (0, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-54969) 16777216, #[(⟨5, 191, 0, 1, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 191, 0, 1, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 759, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5887, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5950, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02300, maskMove45), (EN.Certificate.SharedKeys.v05891, maskMove46), (EN.Certificate.SharedKeys.v06820, maskMove11), (EN.Certificate.SharedKeys.v08918, maskMove12), (EN.Certificate.SharedKeys.v09366, maskMove41), (EN.Certificate.SharedKeys.v08925, maskMove14), (EN.Certificate.SharedKeys.v09373, maskMove15), (EN.Certificate.SharedKeys.v12146, maskMove16), (EN.Certificate.SharedKeys.v12242, maskMove42), (EN.Certificate.SharedKeys.v13036, maskMove47), (EN.Certificate.SharedKeys.v13197, maskMove19), (EN.Certificate.SharedKeys.v13835, maskMove20), (EN.Certificate.SharedKeys.v14111, maskMove21), (EN.Certificate.SharedKeys.v13842, maskMove22), (EN.Certificate.SharedKeys.v14118, maskMove23), (EN.Certificate.SharedKeys.v14335, maskMove24), (EN.Certificate.SharedKeys.v14427, maskMove25)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-54969) 16777216, #[(⟨5, 191, 0, 1, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 191, 0, 1, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 759, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5887, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5950, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (0, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-362069) 33554432, #[(⟨5, 191, 0, 1, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 191, 0, 1, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 5873, 5, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5919, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5950, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5951, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6014, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6015, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6014, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02296, maskMove9), (EN.Certificate.SharedKeys.v11990, maskMove39), (EN.Certificate.SharedKeys.v12478, maskMove30), (EN.Certificate.SharedKeys.v13036, maskMove47), (EN.Certificate.SharedKeys.v13197, maskMove19), (EN.Certificate.SharedKeys.v13036, maskMove48), (EN.Certificate.SharedKeys.v13197, maskMove31), (EN.Certificate.SharedKeys.v13835, maskMove20), (EN.Certificate.SharedKeys.v14111, maskMove21), (EN.Certificate.SharedKeys.v13065, maskMove44), (EN.Certificate.SharedKeys.v13243, maskMove32), (EN.Certificate.SharedKeys.v13842, maskMove22), (EN.Certificate.SharedKeys.v14118, maskMove23), (EN.Certificate.SharedKeys.v13842, maskMove38), (EN.Certificate.SharedKeys.v14118, maskMove33), (EN.Certificate.SharedKeys.v14335, maskMove24), (EN.Certificate.SharedKeys.v14427, maskMove25)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨759, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-231255) 33554432, #[(⟨6, 759, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7151, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39663, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39919, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48047, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48109, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48631, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48637, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05917, maskMove49), (EN.Certificate.SharedKeys.v16492, maskMove50), (EN.Certificate.SharedKeys.v17260, maskMove51), (EN.Certificate.SharedKeys.v18568, maskMove52), (EN.Certificate.SharedKeys.v19361, maskMove53), (EN.Certificate.SharedKeys.v18568, maskMove54), (EN.Certificate.SharedKeys.v19361, maskMove55), (EN.Certificate.SharedKeys.v22621, maskMove56), (EN.Certificate.SharedKeys.v23187, maskMove57), (EN.Certificate.SharedKeys.v22405, maskMove58), (EN.Certificate.SharedKeys.v24382, maskMove59), (EN.Certificate.SharedKeys.v26229, maskMove60), (EN.Certificate.SharedKeys.v26929, maskMove61), (EN.Certificate.SharedKeys.v26229, maskMove62), (EN.Certificate.SharedKeys.v26929, maskMove63), (EN.Certificate.SharedKeys.v30376, maskMove64), (EN.Certificate.SharedKeys.v30838, maskMove65), (EN.Certificate.SharedKeys.v24319, maskMove66), (EN.Certificate.SharedKeys.v24402, maskMove67), (EN.Certificate.SharedKeys.v26819, maskMove68), (EN.Certificate.SharedKeys.v26963, maskMove69), (EN.Certificate.SharedKeys.v26819, maskMove70), (EN.Certificate.SharedKeys.v26963, maskMove71), (EN.Certificate.SharedKeys.v30810, maskMove72), (EN.Certificate.SharedKeys.v30855, maskMove73), (EN.Certificate.SharedKeys.v31681, maskMove74), (EN.Certificate.SharedKeys.v31721, maskMove75), (EN.Certificate.SharedKeys.v31820, maskMove76), (EN.Certificate.SharedKeys.v31883, maskMove77), (EN.Certificate.SharedKeys.v31820, maskMove78), (EN.Certificate.SharedKeys.v31883, maskMove79), (EN.Certificate.SharedKeys.v31973, maskMove80), (EN.Certificate.SharedKeys.v32022, maskMove81)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨759, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-431465) 67108864, #[(⟨6, 759, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7151, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39663, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39919, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48109, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48047, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48631, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48637, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05916, maskMove49), (EN.Certificate.SharedKeys.v16504, maskMove82), (EN.Certificate.SharedKeys.v17260, maskMove51), (EN.Certificate.SharedKeys.v18598, maskMove83), (EN.Certificate.SharedKeys.v19361, maskMove53), (EN.Certificate.SharedKeys.v18598, maskMove84), (EN.Certificate.SharedKeys.v19361, maskMove55), (EN.Certificate.SharedKeys.v22642, maskMove85), (EN.Certificate.SharedKeys.v23187, maskMove57), (EN.Certificate.SharedKeys.v24301, maskMove86), (EN.Certificate.SharedKeys.v24382, maskMove59), (EN.Certificate.SharedKeys.v26785, maskMove87), (EN.Certificate.SharedKeys.v26929, maskMove61), (EN.Certificate.SharedKeys.v26785, maskMove88), (EN.Certificate.SharedKeys.v26929, maskMove63), (EN.Certificate.SharedKeys.v30786, maskMove89), (EN.Certificate.SharedKeys.v30838, maskMove65), (EN.Certificate.SharedKeys.v22432, maskMove90), (EN.Certificate.SharedKeys.v24402, maskMove67), (EN.Certificate.SharedKeys.v26263, maskMove91), (EN.Certificate.SharedKeys.v26963, maskMove69), (EN.Certificate.SharedKeys.v26263, maskMove92), (EN.Certificate.SharedKeys.v26963, maskMove71), (EN.Certificate.SharedKeys.v30387, maskMove93), (EN.Certificate.SharedKeys.v30855, maskMove73), (EN.Certificate.SharedKeys.v31692, maskMove94), (EN.Certificate.SharedKeys.v31721, maskMove75), (EN.Certificate.SharedKeys.v31838, maskMove95), (EN.Certificate.SharedKeys.v31883, maskMove77), (EN.Certificate.SharedKeys.v31838, maskMove96), (EN.Certificate.SharedKeys.v31883, maskMove79), (EN.Certificate.SharedKeys.v31984, maskMove97), (EN.Certificate.SharedKeys.v32022, maskMove81)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex1 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨759, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (27303) 33554432, #[(⟨6, 759, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6887, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39919, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05915, maskMove98), (EN.Certificate.SharedKeys.v18376, maskMove99), (EN.Certificate.SharedKeys.v18568, maskMove52), (EN.Certificate.SharedKeys.v18598, maskMove83), (EN.Certificate.SharedKeys.v19361, maskMove53), (EN.Certificate.SharedKeys.v22506, maskMove100), (EN.Certificate.SharedKeys.v22621, maskMove56), (EN.Certificate.SharedKeys.v22642, maskMove85), (EN.Certificate.SharedKeys.v23187, maskMove57), (EN.Certificate.SharedKeys.v26029, maskMove101), (EN.Certificate.SharedKeys.v26229, maskMove60), (EN.Certificate.SharedKeys.v26785, maskMove87), (EN.Certificate.SharedKeys.v26929, maskMove61), (EN.Certificate.SharedKeys.v30333, maskMove102), (EN.Certificate.SharedKeys.v30376, maskMove64), (EN.Certificate.SharedKeys.v30786, maskMove89), (EN.Certificate.SharedKeys.v30838, maskMove65), (EN.Certificate.SharedKeys.v26050, maskMove103), (EN.Certificate.SharedKeys.v26819, maskMove68), (EN.Certificate.SharedKeys.v26263, maskMove91), (EN.Certificate.SharedKeys.v26963, maskMove69), (EN.Certificate.SharedKeys.v30349, maskMove104), (EN.Certificate.SharedKeys.v30810, maskMove72), (EN.Certificate.SharedKeys.v30387, maskMove93), (EN.Certificate.SharedKeys.v30855, maskMove73), (EN.Certificate.SharedKeys.v31754, maskMove105), (EN.Certificate.SharedKeys.v31820, maskMove76), (EN.Certificate.SharedKeys.v31838, maskMove95), (EN.Certificate.SharedKeys.v31883, maskMove77), (EN.Certificate.SharedKeys.v31919, maskMove106), (EN.Certificate.SharedKeys.v31973, maskMove80), (EN.Certificate.SharedKeys.v31984, maskMove97), (EN.Certificate.SharedKeys.v32022, maskMove81)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex2 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (27303) 33554432, #[(⟨6, 759, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6887, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39919, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨759, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-154505) 16777216, #[(⟨6, 759, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39534, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43895, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48045, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48629, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48629, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48631, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48636, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05914, maskMove49), (EN.Certificate.SharedKeys.v21966, maskMove107), (EN.Certificate.SharedKeys.v22405, maskMove58), (EN.Certificate.SharedKeys.v24301, maskMove86), (EN.Certificate.SharedKeys.v24382, maskMove59), (EN.Certificate.SharedKeys.v26029, maskMove101), (EN.Certificate.SharedKeys.v26229, maskMove60), (EN.Certificate.SharedKeys.v26785, maskMove87), (EN.Certificate.SharedKeys.v26929, maskMove61), (EN.Certificate.SharedKeys.v26029, maskMove108), (EN.Certificate.SharedKeys.v26229, maskMove62), (EN.Certificate.SharedKeys.v26785, maskMove88), (EN.Certificate.SharedKeys.v26929, maskMove63), (EN.Certificate.SharedKeys.v30333, maskMove102), (EN.Certificate.SharedKeys.v30376, maskMove64), (EN.Certificate.SharedKeys.v30786, maskMove89), (EN.Certificate.SharedKeys.v30838, maskMove65), (EN.Certificate.SharedKeys.v31640, maskMove109), (EN.Certificate.SharedKeys.v31681, maskMove74), (EN.Certificate.SharedKeys.v31692, maskMove94), (EN.Certificate.SharedKeys.v31721, maskMove75), (EN.Certificate.SharedKeys.v31754, maskMove105), (EN.Certificate.SharedKeys.v31820, maskMove76), (EN.Certificate.SharedKeys.v31838, maskMove95), (EN.Certificate.SharedKeys.v31883, maskMove77), (EN.Certificate.SharedKeys.v31754, maskMove110), (EN.Certificate.SharedKeys.v31820, maskMove78), (EN.Certificate.SharedKeys.v31838, maskMove96), (EN.Certificate.SharedKeys.v31883, maskMove79), (EN.Certificate.SharedKeys.v31919, maskMove106), (EN.Certificate.SharedKeys.v31973, maskMove80), (EN.Certificate.SharedKeys.v31984, maskMove97), (EN.Certificate.SharedKeys.v32022, maskMove81)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06512
end
