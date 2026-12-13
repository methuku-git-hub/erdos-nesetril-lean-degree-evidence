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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P005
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
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063
public import ENReplay.Keys.P002
public import ENReplay.Keys.P007
public import ENReplay.Keys.P008
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760
public import ENReplay.Keys.P011
public import ENReplay.Keys.P013
public import ENReplay.Keys.P016
public import ENReplay.Keys.P019
public import ENReplay.Keys.P037
public import ENReplay.Keys.P040
public import ENReplay.Keys.P042
public import ENReplay.Keys.P043
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows06592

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
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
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
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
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
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 4
  source := 17263
  destination := 5950
  witness := ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩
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
  source := 2671
  destination := 759
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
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
  source := 10863
  destination := 1783
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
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
  source := 27247
  destination := 6014
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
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
  level := 4
  source := 17007
  destination := 5873
  witness := ⟨#[1, 2, 3, 4, 0, 5], #[4, 0, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 17023
  destination := 5919
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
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
  source := 25215
  destination := 5951
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 759
  destination := 759
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 2551
  destination := 2551
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 3575
  destination := 3055
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 18935
  destination := 6895
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 19959
  destination := 7151
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 133623
  destination := 6895
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 134647
  destination := 7151
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 150007
  destination := 39663
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 151031
  destination := 39919
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 526839
  destination := 39550
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 527863
  destination := 41967
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 543223
  destination := 43895
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 544247
  destination := 44015
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 657911
  destination := 43895
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 658935
  destination := 44015
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 674295
  destination := 48047
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 675319
  destination := 48111
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1051127
  destination := 41965
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1052151
  destination := 41967
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1067511
  destination := 44013
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1068535
  destination := 44015
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1182199
  destination := 44013
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1183223
  destination := 44015
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1198583
  destination := 48109
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1199607
  destination := 48111
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1575415
  destination := 48625
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1576439
  destination := 48627
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1591799
  destination := 48629
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1592823
  destination := 48631
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1706487
  destination := 48629
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1707511
  destination := 48631
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1722871
  destination := 48637
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1723895
  destination := 48639
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 3543
  destination := 2551
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 19927
  destination := 6895
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 134615
  destination := 6895
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 150999
  destination := 39663
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 527831
  destination := 41965
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 544215
  destination := 44013
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 658903
  destination := 44013
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 675287
  destination := 48109
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1052119
  destination := 39550
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1068503
  destination := 43895
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1183191
  destination := 43895
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1199575
  destination := 48047
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1576407
  destination := 48625
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1592791
  destination := 48629
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1707479
  destination := 48629
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1723863
  destination := 48637
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 18903
  destination := 6887
  witness := ⟨#[1, 2, 0, 3, 4, 5, 6], #[2, 0, 1, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 149975
  destination := 39655
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 543191
  destination := 43891
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 674263
  destination := 48045
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 1067479
  destination := 43891
  witness := ⟨#[2, 0, 1, 5, 6, 3, 4], #[1, 2, 0, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 1198551
  destination := 48045
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 1591767
  destination := 48628
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1722839
  destination := 48636
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 133591
  destination := 6887
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 657879
  destination := 43891
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1182167
  destination := 43891
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 1706455
  destination := 48628
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 526807
  destination := 39534
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 1575383
  destination := 48624
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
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
  level := 4
  source := 639
  destination := 639
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 8831
  destination := 767
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 8815
  destination := 759
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 3
  source := 191
  destination := 191
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 879
  destination := 759
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 17263
  destination := 5950
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 4
  source := 19055
  destination := 5950
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (7847) 33554432, #[(⟨5, 191, 0, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 191, 0, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 759, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 0, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 0, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5887, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5950, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 1, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02336, maskMove0), (EN.Certificate.SharedKeys.v05891, maskMove1), (EN.Certificate.SharedKeys.v06839, maskMove2), (EN.Certificate.SharedKeys.v08938, maskMove3), (EN.Certificate.SharedKeys.v09384, maskMove4), (EN.Certificate.SharedKeys.v08946, maskMove5), (EN.Certificate.SharedKeys.v09392, maskMove6), (EN.Certificate.SharedKeys.v12158, maskMove7), (EN.Certificate.SharedKeys.v12252, maskMove8), (EN.Certificate.SharedKeys.v13036, maskMove9), (EN.Certificate.SharedKeys.v13222, maskMove10), (EN.Certificate.SharedKeys.v13876, maskMove11), (EN.Certificate.SharedKeys.v14152, maskMove12), (EN.Certificate.SharedKeys.v13884, maskMove13), (EN.Certificate.SharedKeys.v14160, maskMove14), (EN.Certificate.SharedKeys.v14363, maskMove15), (EN.Certificate.SharedKeys.v14455, maskMove16)]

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
  replayPatternAt 3 ⟨191, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-339225) 33554432, #[(⟨5, 191, 0, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 191, 0, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 759, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 0, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5887, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5950, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02332, maskMove0), (EN.Certificate.SharedKeys.v05927, maskMove17), (EN.Certificate.SharedKeys.v06885, maskMove18), (EN.Certificate.SharedKeys.v08938, maskMove3), (EN.Certificate.SharedKeys.v09384, maskMove4), (EN.Certificate.SharedKeys.v08992, maskMove19), (EN.Certificate.SharedKeys.v09429, maskMove20), (EN.Certificate.SharedKeys.v12158, maskMove7), (EN.Certificate.SharedKeys.v12252, maskMove8), (EN.Certificate.SharedKeys.v13091, maskMove21), (EN.Certificate.SharedKeys.v13269, maskMove22), (EN.Certificate.SharedKeys.v13876, maskMove11), (EN.Certificate.SharedKeys.v14152, maskMove12), (EN.Certificate.SharedKeys.v13929, maskMove23), (EN.Certificate.SharedKeys.v14205, maskMove24), (EN.Certificate.SharedKeys.v14363, maskMove15), (EN.Certificate.SharedKeys.v14455, maskMove16)]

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
  replayPatternAt 3 ⟨191, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-659091) 67108864, #[(⟨5, 191, 0, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 191, 0, 4, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 5873, 5, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5919, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5950, 2, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 1, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02328, maskMove0), (EN.Certificate.SharedKeys.v11996, maskMove25), (EN.Certificate.SharedKeys.v12488, maskMove26), (EN.Certificate.SharedKeys.v13036, maskMove9), (EN.Certificate.SharedKeys.v13222, maskMove10), (EN.Certificate.SharedKeys.v13091, maskMove21), (EN.Certificate.SharedKeys.v13269, maskMove22), (EN.Certificate.SharedKeys.v13876, maskMove11), (EN.Certificate.SharedKeys.v14152, maskMove12), (EN.Certificate.SharedKeys.v13102, maskMove27), (EN.Certificate.SharedKeys.v13285, maskMove28), (EN.Certificate.SharedKeys.v13884, maskMove13), (EN.Certificate.SharedKeys.v14160, maskMove14), (EN.Certificate.SharedKeys.v13929, maskMove23), (EN.Certificate.SharedKeys.v14205, maskMove24), (EN.Certificate.SharedKeys.v14363, maskMove15), (EN.Certificate.SharedKeys.v14455, maskMove16)]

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
  replayPatternAt 4 ⟨759, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (104797) 33554432, #[(⟨6, 759, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39919, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05947, maskMove29), (EN.Certificate.SharedKeys.v16497, maskMove30), (EN.Certificate.SharedKeys.v17267, maskMove31), (EN.Certificate.SharedKeys.v18574, maskMove32), (EN.Certificate.SharedKeys.v19366, maskMove33), (EN.Certificate.SharedKeys.v18582, maskMove34), (EN.Certificate.SharedKeys.v19373, maskMove35), (EN.Certificate.SharedKeys.v22627, maskMove36), (EN.Certificate.SharedKeys.v23192, maskMove37), (EN.Certificate.SharedKeys.v22412, maskMove38), (EN.Certificate.SharedKeys.v24389, maskMove39), (EN.Certificate.SharedKeys.v26235, maskMove40), (EN.Certificate.SharedKeys.v26937, maskMove41), (EN.Certificate.SharedKeys.v26252, maskMove42), (EN.Certificate.SharedKeys.v26946, maskMove43), (EN.Certificate.SharedKeys.v30381, maskMove44), (EN.Certificate.SharedKeys.v30844, maskMove45), (EN.Certificate.SharedKeys.v24321, maskMove46), (EN.Certificate.SharedKeys.v24405, maskMove47), (EN.Certificate.SharedKeys.v26823, maskMove48), (EN.Certificate.SharedKeys.v26967, maskMove49), (EN.Certificate.SharedKeys.v26828, maskMove50), (EN.Certificate.SharedKeys.v26972, maskMove51), (EN.Certificate.SharedKeys.v30815, maskMove52), (EN.Certificate.SharedKeys.v30860, maskMove53), (EN.Certificate.SharedKeys.v31686, maskMove54), (EN.Certificate.SharedKeys.v31726, maskMove55), (EN.Certificate.SharedKeys.v31825, maskMove56), (EN.Certificate.SharedKeys.v31888, maskMove57), (EN.Certificate.SharedKeys.v31831, maskMove58), (EN.Certificate.SharedKeys.v31893, maskMove59), (EN.Certificate.SharedKeys.v31978, maskMove60), (EN.Certificate.SharedKeys.v32027, maskMove61)]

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
  replayPatternAt 4 ⟨759, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (267825) 33554432, #[(⟨6, 759, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39919, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05946, maskMove29), (EN.Certificate.SharedKeys.v16506, maskMove62), (EN.Certificate.SharedKeys.v17267, maskMove31), (EN.Certificate.SharedKeys.v18600, maskMove63), (EN.Certificate.SharedKeys.v19366, maskMove33), (EN.Certificate.SharedKeys.v18604, maskMove64), (EN.Certificate.SharedKeys.v19373, maskMove35), (EN.Certificate.SharedKeys.v22644, maskMove65), (EN.Certificate.SharedKeys.v23192, maskMove37), (EN.Certificate.SharedKeys.v24307, maskMove66), (EN.Certificate.SharedKeys.v24389, maskMove39), (EN.Certificate.SharedKeys.v26793, maskMove67), (EN.Certificate.SharedKeys.v26937, maskMove41), (EN.Certificate.SharedKeys.v26802, maskMove68), (EN.Certificate.SharedKeys.v26946, maskMove43), (EN.Certificate.SharedKeys.v30795, maskMove69), (EN.Certificate.SharedKeys.v30844, maskMove45), (EN.Certificate.SharedKeys.v22433, maskMove70), (EN.Certificate.SharedKeys.v24405, maskMove47), (EN.Certificate.SharedKeys.v26265, maskMove71), (EN.Certificate.SharedKeys.v26967, maskMove49), (EN.Certificate.SharedKeys.v26274, maskMove72), (EN.Certificate.SharedKeys.v26972, maskMove51), (EN.Certificate.SharedKeys.v30392, maskMove73), (EN.Certificate.SharedKeys.v30860, maskMove53), (EN.Certificate.SharedKeys.v31694, maskMove74), (EN.Certificate.SharedKeys.v31726, maskMove55), (EN.Certificate.SharedKeys.v31840, maskMove75), (EN.Certificate.SharedKeys.v31888, maskMove57), (EN.Certificate.SharedKeys.v31843, maskMove76), (EN.Certificate.SharedKeys.v31893, maskMove59), (EN.Certificate.SharedKeys.v31986, maskMove77), (EN.Certificate.SharedKeys.v32027, maskMove61)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨759, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-59299) 33554432, #[(⟨6, 759, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6887, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39919, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05945, maskMove29), (EN.Certificate.SharedKeys.v18376, maskMove78), (EN.Certificate.SharedKeys.v18574, maskMove32), (EN.Certificate.SharedKeys.v18600, maskMove63), (EN.Certificate.SharedKeys.v19366, maskMove33), (EN.Certificate.SharedKeys.v22511, maskMove79), (EN.Certificate.SharedKeys.v22627, maskMove36), (EN.Certificate.SharedKeys.v22644, maskMove65), (EN.Certificate.SharedKeys.v23192, maskMove37), (EN.Certificate.SharedKeys.v26033, maskMove80), (EN.Certificate.SharedKeys.v26235, maskMove40), (EN.Certificate.SharedKeys.v26793, maskMove67), (EN.Certificate.SharedKeys.v26937, maskMove41), (EN.Certificate.SharedKeys.v30341, maskMove81), (EN.Certificate.SharedKeys.v30381, maskMove44), (EN.Certificate.SharedKeys.v30795, maskMove69), (EN.Certificate.SharedKeys.v30844, maskMove45), (EN.Certificate.SharedKeys.v26050, maskMove82), (EN.Certificate.SharedKeys.v26823, maskMove48), (EN.Certificate.SharedKeys.v26265, maskMove71), (EN.Certificate.SharedKeys.v26967, maskMove49), (EN.Certificate.SharedKeys.v30354, maskMove83), (EN.Certificate.SharedKeys.v30815, maskMove52), (EN.Certificate.SharedKeys.v30392, maskMove73), (EN.Certificate.SharedKeys.v30860, maskMove53), (EN.Certificate.SharedKeys.v31759, maskMove84), (EN.Certificate.SharedKeys.v31825, maskMove56), (EN.Certificate.SharedKeys.v31840, maskMove75), (EN.Certificate.SharedKeys.v31888, maskMove57), (EN.Certificate.SharedKeys.v31924, maskMove85), (EN.Certificate.SharedKeys.v31978, maskMove60), (EN.Certificate.SharedKeys.v31986, maskMove77), (EN.Certificate.SharedKeys.v32027, maskMove61)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨759, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-770493) 67108864, #[(⟨6, 759, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6887, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39919, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05944, maskMove29), (EN.Certificate.SharedKeys.v18382, maskMove86), (EN.Certificate.SharedKeys.v18582, maskMove34), (EN.Certificate.SharedKeys.v18604, maskMove64), (EN.Certificate.SharedKeys.v19373, maskMove35), (EN.Certificate.SharedKeys.v22511, maskMove79), (EN.Certificate.SharedKeys.v22627, maskMove36), (EN.Certificate.SharedKeys.v22644, maskMove65), (EN.Certificate.SharedKeys.v23192, maskMove37), (EN.Certificate.SharedKeys.v26041, maskMove87), (EN.Certificate.SharedKeys.v26252, maskMove42), (EN.Certificate.SharedKeys.v26802, maskMove68), (EN.Certificate.SharedKeys.v26946, maskMove43), (EN.Certificate.SharedKeys.v30341, maskMove81), (EN.Certificate.SharedKeys.v30381, maskMove44), (EN.Certificate.SharedKeys.v30795, maskMove69), (EN.Certificate.SharedKeys.v30844, maskMove45), (EN.Certificate.SharedKeys.v26058, maskMove88), (EN.Certificate.SharedKeys.v26828, maskMove50), (EN.Certificate.SharedKeys.v26274, maskMove72), (EN.Certificate.SharedKeys.v26972, maskMove51), (EN.Certificate.SharedKeys.v30354, maskMove83), (EN.Certificate.SharedKeys.v30815, maskMove52), (EN.Certificate.SharedKeys.v30392, maskMove73), (EN.Certificate.SharedKeys.v30860, maskMove53), (EN.Certificate.SharedKeys.v31764, maskMove89), (EN.Certificate.SharedKeys.v31831, maskMove58), (EN.Certificate.SharedKeys.v31843, maskMove76), (EN.Certificate.SharedKeys.v31893, maskMove59), (EN.Certificate.SharedKeys.v31924, maskMove85), (EN.Certificate.SharedKeys.v31978, maskMove60), (EN.Certificate.SharedKeys.v31986, maskMove77), (EN.Certificate.SharedKeys.v32027, maskMove61)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex3 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨759, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-1425355) 67108864, #[(⟨6, 759, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39534, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05943, maskMove29), (EN.Certificate.SharedKeys.v21972, maskMove90), (EN.Certificate.SharedKeys.v22412, maskMove38), (EN.Certificate.SharedKeys.v24307, maskMove66), (EN.Certificate.SharedKeys.v24389, maskMove39), (EN.Certificate.SharedKeys.v26033, maskMove80), (EN.Certificate.SharedKeys.v26235, maskMove40), (EN.Certificate.SharedKeys.v26793, maskMove67), (EN.Certificate.SharedKeys.v26937, maskMove41), (EN.Certificate.SharedKeys.v26041, maskMove87), (EN.Certificate.SharedKeys.v26252, maskMove42), (EN.Certificate.SharedKeys.v26802, maskMove68), (EN.Certificate.SharedKeys.v26946, maskMove43), (EN.Certificate.SharedKeys.v30341, maskMove81), (EN.Certificate.SharedKeys.v30381, maskMove44), (EN.Certificate.SharedKeys.v30795, maskMove69), (EN.Certificate.SharedKeys.v30844, maskMove45), (EN.Certificate.SharedKeys.v31645, maskMove91), (EN.Certificate.SharedKeys.v31686, maskMove54), (EN.Certificate.SharedKeys.v31694, maskMove74), (EN.Certificate.SharedKeys.v31726, maskMove55), (EN.Certificate.SharedKeys.v31759, maskMove84), (EN.Certificate.SharedKeys.v31825, maskMove56), (EN.Certificate.SharedKeys.v31840, maskMove75), (EN.Certificate.SharedKeys.v31888, maskMove57), (EN.Certificate.SharedKeys.v31764, maskMove89), (EN.Certificate.SharedKeys.v31831, maskMove58), (EN.Certificate.SharedKeys.v31843, maskMove76), (EN.Certificate.SharedKeys.v31893, maskMove59), (EN.Certificate.SharedKeys.v31924, maskMove85), (EN.Certificate.SharedKeys.v31978, maskMove60), (EN.Certificate.SharedKeys.v31986, maskMove77), (EN.Certificate.SharedKeys.v32027, maskMove61)]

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
  replayPatternAt 4 ⟨759, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-364559) 67108864, #[(⟨6, 759, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39534, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05942, maskMove29), (EN.Certificate.SharedKeys.v21987, maskMove92), (EN.Certificate.SharedKeys.v24321, maskMove46), (EN.Certificate.SharedKeys.v22433, maskMove70), (EN.Certificate.SharedKeys.v24405, maskMove47), (EN.Certificate.SharedKeys.v26050, maskMove82), (EN.Certificate.SharedKeys.v26823, maskMove48), (EN.Certificate.SharedKeys.v26265, maskMove71), (EN.Certificate.SharedKeys.v26967, maskMove49), (EN.Certificate.SharedKeys.v26058, maskMove88), (EN.Certificate.SharedKeys.v26828, maskMove50), (EN.Certificate.SharedKeys.v26274, maskMove72), (EN.Certificate.SharedKeys.v26972, maskMove51), (EN.Certificate.SharedKeys.v30354, maskMove83), (EN.Certificate.SharedKeys.v30815, maskMove52), (EN.Certificate.SharedKeys.v30392, maskMove73), (EN.Certificate.SharedKeys.v30860, maskMove53), (EN.Certificate.SharedKeys.v31645, maskMove91), (EN.Certificate.SharedKeys.v31686, maskMove54), (EN.Certificate.SharedKeys.v31694, maskMove74), (EN.Certificate.SharedKeys.v31726, maskMove55), (EN.Certificate.SharedKeys.v31759, maskMove84), (EN.Certificate.SharedKeys.v31825, maskMove56), (EN.Certificate.SharedKeys.v31840, maskMove75), (EN.Certificate.SharedKeys.v31888, maskMove57), (EN.Certificate.SharedKeys.v31764, maskMove89), (EN.Certificate.SharedKeys.v31831, maskMove58), (EN.Certificate.SharedKeys.v31843, maskMove76), (EN.Certificate.SharedKeys.v31893, maskMove59), (EN.Certificate.SharedKeys.v31924, maskMove85), (EN.Certificate.SharedKeys.v31978, maskMove60), (EN.Certificate.SharedKeys.v31986, maskMove77), (EN.Certificate.SharedKeys.v32027, maskMove61)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex5 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-1258147) 33554432, #[(⟨5, 191, 3, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 191, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 639, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1791, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1791, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5887, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5919, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6015, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6015, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02370, maskMove0), (EN.Certificate.SharedKeys.v04672, maskMove93), (EN.Certificate.SharedKeys.v06944, maskMove2), (EN.Certificate.SharedKeys.v06944, maskMove18), (EN.Certificate.SharedKeys.v09441, maskMove4), (EN.Certificate.SharedKeys.v06945, maskMove94), (EN.Certificate.SharedKeys.v09442, maskMove6), (EN.Certificate.SharedKeys.v09442, maskMove20), (EN.Certificate.SharedKeys.v12264, maskMove8), (EN.Certificate.SharedKeys.v12447, maskMove26), (EN.Certificate.SharedKeys.v13290, maskMove10), (EN.Certificate.SharedKeys.v13290, maskMove22), (EN.Certificate.SharedKeys.v14211, maskMove12), (EN.Certificate.SharedKeys.v13291, maskMove28), (EN.Certificate.SharedKeys.v14212, maskMove14), (EN.Certificate.SharedKeys.v14212, maskMove24), (EN.Certificate.SharedKeys.v14468, maskMove16)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-1224141) 33554432, #[(⟨5, 191, 3, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 191, 3, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 759, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1791, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 5879, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5887, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5950, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6015, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6142, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02366, maskMove0), (EN.Certificate.SharedKeys.v05952, maskMove95), (EN.Certificate.SharedKeys.v06945, maskMove94), (EN.Certificate.SharedKeys.v09006, maskMove5), (EN.Certificate.SharedKeys.v09442, maskMove6), (EN.Certificate.SharedKeys.v09006, maskMove19), (EN.Certificate.SharedKeys.v09442, maskMove20), (EN.Certificate.SharedKeys.v12184, maskMove7), (EN.Certificate.SharedKeys.v12264, maskMove8), (EN.Certificate.SharedKeys.v13108, maskMove27), (EN.Certificate.SharedKeys.v13291, maskMove28), (EN.Certificate.SharedKeys.v13936, maskMove13), (EN.Certificate.SharedKeys.v14212, maskMove14), (EN.Certificate.SharedKeys.v13936, maskMove23), (EN.Certificate.SharedKeys.v14212, maskMove24), (EN.Certificate.SharedKeys.v14376, maskMove15), (EN.Certificate.SharedKeys.v14468, maskMove16)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-637119) 67108864, #[(⟨5, 191, 3, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 191, 3, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 759, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5887, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5950, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02367, maskMove96), (EN.Certificate.SharedKeys.v05951, maskMove97), (EN.Certificate.SharedKeys.v06944, maskMove2), (EN.Certificate.SharedKeys.v09005, maskMove3), (EN.Certificate.SharedKeys.v09441, maskMove4), (EN.Certificate.SharedKeys.v09006, maskMove5), (EN.Certificate.SharedKeys.v09442, maskMove6), (EN.Certificate.SharedKeys.v12184, maskMove7), (EN.Certificate.SharedKeys.v12264, maskMove8), (EN.Certificate.SharedKeys.v13107, maskMove98), (EN.Certificate.SharedKeys.v13290, maskMove10), (EN.Certificate.SharedKeys.v13935, maskMove11), (EN.Certificate.SharedKeys.v14211, maskMove12), (EN.Certificate.SharedKeys.v13936, maskMove13), (EN.Certificate.SharedKeys.v14212, maskMove14), (EN.Certificate.SharedKeys.v14376, maskMove15), (EN.Certificate.SharedKeys.v14468, maskMove16)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-637119) 67108864, #[(⟨5, 191, 3, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 191, 3, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 759, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5887, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5950, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-277601) 67108864, #[(⟨5, 191, 3, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 191, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 5873, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5919, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5950, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5951, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6014, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6015, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6014, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02365, maskMove0), (EN.Certificate.SharedKeys.v11945, maskMove25), (EN.Certificate.SharedKeys.v12447, maskMove26), (EN.Certificate.SharedKeys.v13107, maskMove98), (EN.Certificate.SharedKeys.v13290, maskMove10), (EN.Certificate.SharedKeys.v13107, maskMove99), (EN.Certificate.SharedKeys.v13290, maskMove22), (EN.Certificate.SharedKeys.v13935, maskMove11), (EN.Certificate.SharedKeys.v14211, maskMove12), (EN.Certificate.SharedKeys.v13108, maskMove27), (EN.Certificate.SharedKeys.v13291, maskMove28), (EN.Certificate.SharedKeys.v13936, maskMove13), (EN.Certificate.SharedKeys.v14212, maskMove14), (EN.Certificate.SharedKeys.v13936, maskMove23), (EN.Certificate.SharedKeys.v14212, maskMove24), (EN.Certificate.SharedKeys.v14376, maskMove15), (EN.Certificate.SharedKeys.v14468, maskMove16)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨759, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-198399) 16777216, #[(⟨6, 759, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7151, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39663, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39919, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48047, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48109, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48631, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48637, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05953, maskMove29), (EN.Certificate.SharedKeys.v16498, maskMove30), (EN.Certificate.SharedKeys.v17273, maskMove31), (EN.Certificate.SharedKeys.v18591, maskMove32), (EN.Certificate.SharedKeys.v19375, maskMove33), (EN.Certificate.SharedKeys.v18591, maskMove34), (EN.Certificate.SharedKeys.v19375, maskMove35), (EN.Certificate.SharedKeys.v22636, maskMove36), (EN.Certificate.SharedKeys.v23194, maskMove37), (EN.Certificate.SharedKeys.v22419, maskMove38), (EN.Certificate.SharedKeys.v24390, maskMove39), (EN.Certificate.SharedKeys.v26254, maskMove40), (EN.Certificate.SharedKeys.v26947, maskMove41), (EN.Certificate.SharedKeys.v26254, maskMove42), (EN.Certificate.SharedKeys.v26947, maskMove43), (EN.Certificate.SharedKeys.v30382, maskMove44), (EN.Certificate.SharedKeys.v30845, maskMove45), (EN.Certificate.SharedKeys.v24313, maskMove46), (EN.Certificate.SharedKeys.v24406, maskMove47), (EN.Certificate.SharedKeys.v26829, maskMove48), (EN.Certificate.SharedKeys.v26973, maskMove49), (EN.Certificate.SharedKeys.v26829, maskMove50), (EN.Certificate.SharedKeys.v26973, maskMove51), (EN.Certificate.SharedKeys.v30816, maskMove52), (EN.Certificate.SharedKeys.v30861, maskMove53), (EN.Certificate.SharedKeys.v31687, maskMove54), (EN.Certificate.SharedKeys.v31727, maskMove55), (EN.Certificate.SharedKeys.v31832, maskMove56), (EN.Certificate.SharedKeys.v31894, maskMove57), (EN.Certificate.SharedKeys.v31832, maskMove58), (EN.Certificate.SharedKeys.v31894, maskMove59), (EN.Certificate.SharedKeys.v31979, maskMove60), (EN.Certificate.SharedKeys.v32028, maskMove61)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨759, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-145485) 8388608, #[(⟨6, 759, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7151, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39663, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39919, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48109, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48047, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48631, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48637, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05952, maskMove29), (EN.Certificate.SharedKeys.v16507, maskMove62), (EN.Certificate.SharedKeys.v17273, maskMove31), (EN.Certificate.SharedKeys.v18606, maskMove63), (EN.Certificate.SharedKeys.v19375, maskMove33), (EN.Certificate.SharedKeys.v18606, maskMove64), (EN.Certificate.SharedKeys.v19375, maskMove35), (EN.Certificate.SharedKeys.v22647, maskMove65), (EN.Certificate.SharedKeys.v23194, maskMove37), (EN.Certificate.SharedKeys.v24308, maskMove66), (EN.Certificate.SharedKeys.v24390, maskMove39), (EN.Certificate.SharedKeys.v26803, maskMove67), (EN.Certificate.SharedKeys.v26947, maskMove41), (EN.Certificate.SharedKeys.v26803, maskMove68), (EN.Certificate.SharedKeys.v26947, maskMove43), (EN.Certificate.SharedKeys.v30796, maskMove69), (EN.Certificate.SharedKeys.v30845, maskMove45), (EN.Certificate.SharedKeys.v22424, maskMove70), (EN.Certificate.SharedKeys.v24406, maskMove47), (EN.Certificate.SharedKeys.v26267, maskMove71), (EN.Certificate.SharedKeys.v26973, maskMove49), (EN.Certificate.SharedKeys.v26267, maskMove72), (EN.Certificate.SharedKeys.v26973, maskMove51), (EN.Certificate.SharedKeys.v30393, maskMove73), (EN.Certificate.SharedKeys.v30861, maskMove53), (EN.Certificate.SharedKeys.v31695, maskMove74), (EN.Certificate.SharedKeys.v31727, maskMove55), (EN.Certificate.SharedKeys.v31844, maskMove75), (EN.Certificate.SharedKeys.v31894, maskMove57), (EN.Certificate.SharedKeys.v31844, maskMove76), (EN.Certificate.SharedKeys.v31894, maskMove59), (EN.Certificate.SharedKeys.v31987, maskMove77), (EN.Certificate.SharedKeys.v32028, maskMove61)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06592
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06608

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 4
  source := 759
  destination := 759
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 5
  source := 18903
  destination := 6887
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 18935
  destination := 6895
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 19927
  destination := 6895
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 19959
  destination := 7151
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 149975
  destination := 39655
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 150007
  destination := 39663
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 150999
  destination := 39663
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 151031
  destination := 39919
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 543191
  destination := 43891
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 543223
  destination := 43895
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 544215
  destination := 44013
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 544247
  destination := 44015
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 674263
  destination := 48045
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 674295
  destination := 48047
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 675287
  destination := 48109
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 675319
  destination := 48111
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1067479
  destination := 43891
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1067511
  destination := 44013
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1068503
  destination := 43895
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1068535
  destination := 44015
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1198551
  destination := 48045
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1198583
  destination := 48109
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1199575
  destination := 48047
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1199607
  destination := 48111
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1591767
  destination := 48628
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1591799
  destination := 48629
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1592791
  destination := 48629
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1592823
  destination := 48631
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1722839
  destination := 48636
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1722871
  destination := 48637
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1723863
  destination := 48637
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1723895
  destination := 48639
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 4
  source := 759
  destination := 759
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 526807
  destination := 39534
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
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
  source := 527831
  destination := 41965
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 527863
  destination := 41967
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 657879
  destination := 43891
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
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
  source := 658903
  destination := 44013
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 658935
  destination := 44015
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1575383
  destination := 48624
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1575415
  destination := 48625
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1576407
  destination := 48625
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1576439
  destination := 48627
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1706455
  destination := 48628
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1706487
  destination := 48629
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1707479
  destination := 48629
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1707511
  destination := 48631
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1051095
  destination := 39534
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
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
  source := 1052119
  destination := 39550
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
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
  source := 1182167
  destination := 43891
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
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
  source := 1183191
  destination := 43895
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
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
  level := 4
  source := 759
  destination := 759
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 2551
  destination := 2551
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 3575
  destination := 3055
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 133623
  destination := 6895
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 134647
  destination := 7151
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 759
  destination := 759
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 3
  source := 191
  destination := 191
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 639
  destination := 639
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 895
  destination := 767
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 2687
  destination := 767
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 2943
  destination := 1791
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 8831
  destination := 767
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 9087
  destination := 1791
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 10879
  destination := 1791
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 11135
  destination := 5887
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 17023
  destination := 5919
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 17279
  destination := 5951
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 19071
  destination := 5951
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 19327
  destination := 6015
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 25215
  destination := 5951
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 25471
  destination := 6015
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 27263
  destination := 6015
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 27519
  destination := 6143
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 8815
  destination := 759
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 9071
  destination := 1783
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 10863
  destination := 1783
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 11119
  destination := 5879
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 25199
  destination := 5950
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 25455
  destination := 6014
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 27247
  destination := 6014
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 27503
  destination := 6142
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 3
  source := 191
  destination := 191
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 879
  destination := 759
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 2927
  destination := 1783
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 17263
  destination := 5950
  witness := ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 19311
  destination := 6014
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 17007
  destination := 5873
  witness := ⟨#[1, 2, 3, 4, 0, 5], #[4, 0, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 19055
  destination := 5950
  witness := ⟨#[2, 3, 0, 4, 1, 5], #[2, 4, 0, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨759, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (142211) 33554432, #[(⟨6, 759, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6887, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39919, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05951, maskMove0), (EN.Certificate.SharedKeys.v18384, maskMove1), (EN.Certificate.SharedKeys.v18591, maskMove2), (EN.Certificate.SharedKeys.v18606, maskMove3), (EN.Certificate.SharedKeys.v19375, maskMove4), (EN.Certificate.SharedKeys.v22514, maskMove5), (EN.Certificate.SharedKeys.v22636, maskMove6), (EN.Certificate.SharedKeys.v22647, maskMove7), (EN.Certificate.SharedKeys.v23194, maskMove8), (EN.Certificate.SharedKeys.v26043, maskMove9), (EN.Certificate.SharedKeys.v26254, maskMove10), (EN.Certificate.SharedKeys.v26803, maskMove11), (EN.Certificate.SharedKeys.v26947, maskMove12), (EN.Certificate.SharedKeys.v30342, maskMove13), (EN.Certificate.SharedKeys.v30382, maskMove14), (EN.Certificate.SharedKeys.v30796, maskMove15), (EN.Certificate.SharedKeys.v30845, maskMove16), (EN.Certificate.SharedKeys.v26052, maskMove17), (EN.Certificate.SharedKeys.v26829, maskMove18), (EN.Certificate.SharedKeys.v26267, maskMove19), (EN.Certificate.SharedKeys.v26973, maskMove20), (EN.Certificate.SharedKeys.v30355, maskMove21), (EN.Certificate.SharedKeys.v30816, maskMove22), (EN.Certificate.SharedKeys.v30393, maskMove23), (EN.Certificate.SharedKeys.v30861, maskMove24), (EN.Certificate.SharedKeys.v31765, maskMove25), (EN.Certificate.SharedKeys.v31832, maskMove26), (EN.Certificate.SharedKeys.v31844, maskMove27), (EN.Certificate.SharedKeys.v31894, maskMove28), (EN.Certificate.SharedKeys.v31925, maskMove29), (EN.Certificate.SharedKeys.v31979, maskMove30), (EN.Certificate.SharedKeys.v31987, maskMove31), (EN.Certificate.SharedKeys.v32028, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (142211) 33554432, #[(⟨6, 759, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6887, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39919, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨759, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-1121305) 67108864, #[(⟨6, 759, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39534, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43895, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48045, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48629, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48629, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48631, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48636, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05950, maskMove33), (EN.Certificate.SharedKeys.v21973, maskMove34), (EN.Certificate.SharedKeys.v22419, maskMove35), (EN.Certificate.SharedKeys.v24308, maskMove36), (EN.Certificate.SharedKeys.v24390, maskMove37), (EN.Certificate.SharedKeys.v26043, maskMove9), (EN.Certificate.SharedKeys.v26254, maskMove10), (EN.Certificate.SharedKeys.v26803, maskMove11), (EN.Certificate.SharedKeys.v26947, maskMove12), (EN.Certificate.SharedKeys.v26043, maskMove38), (EN.Certificate.SharedKeys.v26254, maskMove39), (EN.Certificate.SharedKeys.v26803, maskMove40), (EN.Certificate.SharedKeys.v26947, maskMove41), (EN.Certificate.SharedKeys.v30342, maskMove13), (EN.Certificate.SharedKeys.v30382, maskMove14), (EN.Certificate.SharedKeys.v30796, maskMove15), (EN.Certificate.SharedKeys.v30845, maskMove16), (EN.Certificate.SharedKeys.v31646, maskMove42), (EN.Certificate.SharedKeys.v31687, maskMove43), (EN.Certificate.SharedKeys.v31695, maskMove44), (EN.Certificate.SharedKeys.v31727, maskMove45), (EN.Certificate.SharedKeys.v31765, maskMove25), (EN.Certificate.SharedKeys.v31832, maskMove26), (EN.Certificate.SharedKeys.v31844, maskMove27), (EN.Certificate.SharedKeys.v31894, maskMove28), (EN.Certificate.SharedKeys.v31765, maskMove46), (EN.Certificate.SharedKeys.v31832, maskMove47), (EN.Certificate.SharedKeys.v31844, maskMove48), (EN.Certificate.SharedKeys.v31894, maskMove49), (EN.Certificate.SharedKeys.v31925, maskMove29), (EN.Certificate.SharedKeys.v31979, maskMove30), (EN.Certificate.SharedKeys.v31987, maskMove31), (EN.Certificate.SharedKeys.v32028, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex4 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨759, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-1197099) 67108864, #[(⟨6, 759, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39534, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43895, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48045, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48629, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48629, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48631, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48636, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05949, maskMove33), (EN.Certificate.SharedKeys.v21978, maskMove50), (EN.Certificate.SharedKeys.v24313, maskMove51), (EN.Certificate.SharedKeys.v22424, maskMove52), (EN.Certificate.SharedKeys.v24406, maskMove53), (EN.Certificate.SharedKeys.v26052, maskMove17), (EN.Certificate.SharedKeys.v26829, maskMove18), (EN.Certificate.SharedKeys.v26267, maskMove19), (EN.Certificate.SharedKeys.v26973, maskMove20), (EN.Certificate.SharedKeys.v26052, maskMove54), (EN.Certificate.SharedKeys.v26829, maskMove55), (EN.Certificate.SharedKeys.v26267, maskMove56), (EN.Certificate.SharedKeys.v26973, maskMove57), (EN.Certificate.SharedKeys.v30355, maskMove21), (EN.Certificate.SharedKeys.v30816, maskMove22), (EN.Certificate.SharedKeys.v30393, maskMove23), (EN.Certificate.SharedKeys.v30861, maskMove24), (EN.Certificate.SharedKeys.v31646, maskMove42), (EN.Certificate.SharedKeys.v31687, maskMove43), (EN.Certificate.SharedKeys.v31695, maskMove44), (EN.Certificate.SharedKeys.v31727, maskMove45), (EN.Certificate.SharedKeys.v31765, maskMove25), (EN.Certificate.SharedKeys.v31832, maskMove26), (EN.Certificate.SharedKeys.v31844, maskMove27), (EN.Certificate.SharedKeys.v31894, maskMove28), (EN.Certificate.SharedKeys.v31765, maskMove46), (EN.Certificate.SharedKeys.v31832, maskMove47), (EN.Certificate.SharedKeys.v31844, maskMove48), (EN.Certificate.SharedKeys.v31894, maskMove49), (EN.Certificate.SharedKeys.v31925, maskMove29), (EN.Certificate.SharedKeys.v31979, maskMove30), (EN.Certificate.SharedKeys.v31987, maskMove31), (EN.Certificate.SharedKeys.v32028, maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex5 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨759, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-874179) 67108864, #[(⟨6, 759, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7151, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39663, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39919, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43895, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48047, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 41965, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48109, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48631, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48637, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05957, maskMove58), (EN.Certificate.SharedKeys.v16501, maskMove59), (EN.Certificate.SharedKeys.v17274, maskMove60), (EN.Certificate.SharedKeys.v18594, maskMove2), (EN.Certificate.SharedKeys.v19376, maskMove4), (EN.Certificate.SharedKeys.v18594, maskMove61), (EN.Certificate.SharedKeys.v19376, maskMove62), (EN.Certificate.SharedKeys.v22638, maskMove6), (EN.Certificate.SharedKeys.v23195, maskMove8), (EN.Certificate.SharedKeys.v22420, maskMove35), (EN.Certificate.SharedKeys.v24393, maskMove37), (EN.Certificate.SharedKeys.v26256, maskMove10), (EN.Certificate.SharedKeys.v26951, maskMove12), (EN.Certificate.SharedKeys.v26256, maskMove39), (EN.Certificate.SharedKeys.v26951, maskMove41), (EN.Certificate.SharedKeys.v30384, maskMove14), (EN.Certificate.SharedKeys.v30848, maskMove16), (EN.Certificate.SharedKeys.v24309, maskMove51), (EN.Certificate.SharedKeys.v24393, maskMove53), (EN.Certificate.SharedKeys.v26807, maskMove18), (EN.Certificate.SharedKeys.v26951, maskMove20), (EN.Certificate.SharedKeys.v26807, maskMove55), (EN.Certificate.SharedKeys.v26951, maskMove57), (EN.Certificate.SharedKeys.v30799, maskMove22), (EN.Certificate.SharedKeys.v30848, maskMove24), (EN.Certificate.SharedKeys.v31689, maskMove43), (EN.Certificate.SharedKeys.v31728, maskMove45), (EN.Certificate.SharedKeys.v31835, maskMove26), (EN.Certificate.SharedKeys.v31895, maskMove28), (EN.Certificate.SharedKeys.v31835, maskMove47), (EN.Certificate.SharedKeys.v31895, maskMove49), (EN.Certificate.SharedKeys.v31981, maskMove30), (EN.Certificate.SharedKeys.v32029, maskMove32)]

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
  replayPatternAt 4 ⟨759, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-874179) 67108864, #[(⟨6, 759, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7151, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39663, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39919, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48109, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39550, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48047, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48631, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48637, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05957, maskMove58), (EN.Certificate.SharedKeys.v16501, maskMove59), (EN.Certificate.SharedKeys.v17274, maskMove60), (EN.Certificate.SharedKeys.v18594, maskMove2), (EN.Certificate.SharedKeys.v19376, maskMove4), (EN.Certificate.SharedKeys.v18594, maskMove61), (EN.Certificate.SharedKeys.v19376, maskMove62), (EN.Certificate.SharedKeys.v22638, maskMove6), (EN.Certificate.SharedKeys.v23195, maskMove8), (EN.Certificate.SharedKeys.v22420, maskMove35), (EN.Certificate.SharedKeys.v24393, maskMove37), (EN.Certificate.SharedKeys.v26256, maskMove10), (EN.Certificate.SharedKeys.v26951, maskMove12), (EN.Certificate.SharedKeys.v26256, maskMove39), (EN.Certificate.SharedKeys.v26951, maskMove41), (EN.Certificate.SharedKeys.v30384, maskMove14), (EN.Certificate.SharedKeys.v30848, maskMove16), (EN.Certificate.SharedKeys.v24309, maskMove51), (EN.Certificate.SharedKeys.v24393, maskMove53), (EN.Certificate.SharedKeys.v26807, maskMove18), (EN.Certificate.SharedKeys.v26951, maskMove20), (EN.Certificate.SharedKeys.v26807, maskMove55), (EN.Certificate.SharedKeys.v26951, maskMove57), (EN.Certificate.SharedKeys.v30799, maskMove22), (EN.Certificate.SharedKeys.v30848, maskMove24), (EN.Certificate.SharedKeys.v31689, maskMove43), (EN.Certificate.SharedKeys.v31728, maskMove45), (EN.Certificate.SharedKeys.v31835, maskMove26), (EN.Certificate.SharedKeys.v31895, maskMove28), (EN.Certificate.SharedKeys.v31835, maskMove47), (EN.Certificate.SharedKeys.v31895, maskMove49), (EN.Certificate.SharedKeys.v31981, maskMove30), (EN.Certificate.SharedKeys.v32029, maskMove32)]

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
  replayPatternAt 4 ⟨759, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1632417) 67108864, #[(⟨6, 759, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6887, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7151, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39919, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43895, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48045, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48047, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48109, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48111, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48628, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48631, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48639, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05956, maskMove63), (EN.Certificate.SharedKeys.v18385, maskMove1), (EN.Certificate.SharedKeys.v18594, maskMove2), (EN.Certificate.SharedKeys.v18594, maskMove3), (EN.Certificate.SharedKeys.v19376, maskMove4), (EN.Certificate.SharedKeys.v22515, maskMove5), (EN.Certificate.SharedKeys.v22638, maskMove6), (EN.Certificate.SharedKeys.v22638, maskMove7), (EN.Certificate.SharedKeys.v23195, maskMove8), (EN.Certificate.SharedKeys.v26045, maskMove9), (EN.Certificate.SharedKeys.v26256, maskMove10), (EN.Certificate.SharedKeys.v26807, maskMove11), (EN.Certificate.SharedKeys.v26951, maskMove12), (EN.Certificate.SharedKeys.v30344, maskMove13), (EN.Certificate.SharedKeys.v30384, maskMove14), (EN.Certificate.SharedKeys.v30799, maskMove15), (EN.Certificate.SharedKeys.v30848, maskMove16), (EN.Certificate.SharedKeys.v26045, maskMove17), (EN.Certificate.SharedKeys.v26807, maskMove18), (EN.Certificate.SharedKeys.v26256, maskMove19), (EN.Certificate.SharedKeys.v26951, maskMove20), (EN.Certificate.SharedKeys.v30344, maskMove21), (EN.Certificate.SharedKeys.v30799, maskMove22), (EN.Certificate.SharedKeys.v30384, maskMove23), (EN.Certificate.SharedKeys.v30848, maskMove24), (EN.Certificate.SharedKeys.v31766, maskMove25), (EN.Certificate.SharedKeys.v31835, maskMove26), (EN.Certificate.SharedKeys.v31835, maskMove27), (EN.Certificate.SharedKeys.v31895, maskMove28), (EN.Certificate.SharedKeys.v31926, maskMove29), (EN.Certificate.SharedKeys.v31981, maskMove30), (EN.Certificate.SharedKeys.v31981, maskMove31), (EN.Certificate.SharedKeys.v32029, maskMove32)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex2 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-1632417) 67108864, #[(⟨6, 759, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6887, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7151, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39919, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43895, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48045, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48047, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48109, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48111, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48628, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48631, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48639, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨759, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-392173) 67108864, #[(⟨6, 759, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39534, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43895, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48045, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48627, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48629, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48631, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48636, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48639, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05955, maskMove58), (EN.Certificate.SharedKeys.v21974, maskMove34), (EN.Certificate.SharedKeys.v22420, maskMove35), (EN.Certificate.SharedKeys.v24309, maskMove36), (EN.Certificate.SharedKeys.v24393, maskMove37), (EN.Certificate.SharedKeys.v26045, maskMove9), (EN.Certificate.SharedKeys.v26256, maskMove10), (EN.Certificate.SharedKeys.v26807, maskMove11), (EN.Certificate.SharedKeys.v26951, maskMove12), (EN.Certificate.SharedKeys.v26045, maskMove38), (EN.Certificate.SharedKeys.v26256, maskMove39), (EN.Certificate.SharedKeys.v26807, maskMove40), (EN.Certificate.SharedKeys.v26951, maskMove41), (EN.Certificate.SharedKeys.v30344, maskMove13), (EN.Certificate.SharedKeys.v30384, maskMove14), (EN.Certificate.SharedKeys.v30799, maskMove15), (EN.Certificate.SharedKeys.v30848, maskMove16), (EN.Certificate.SharedKeys.v31647, maskMove42), (EN.Certificate.SharedKeys.v31689, maskMove43), (EN.Certificate.SharedKeys.v31689, maskMove44), (EN.Certificate.SharedKeys.v31728, maskMove45), (EN.Certificate.SharedKeys.v31766, maskMove25), (EN.Certificate.SharedKeys.v31835, maskMove26), (EN.Certificate.SharedKeys.v31835, maskMove27), (EN.Certificate.SharedKeys.v31895, maskMove28), (EN.Certificate.SharedKeys.v31766, maskMove46), (EN.Certificate.SharedKeys.v31835, maskMove47), (EN.Certificate.SharedKeys.v31835, maskMove48), (EN.Certificate.SharedKeys.v31895, maskMove49), (EN.Certificate.SharedKeys.v31926, maskMove29), (EN.Certificate.SharedKeys.v31981, maskMove30), (EN.Certificate.SharedKeys.v31981, maskMove31), (EN.Certificate.SharedKeys.v32029, maskMove32)]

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
  replayPatternAt 4 ⟨759, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-392173) 67108864, #[(⟨6, 759, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39534, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43895, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48045, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48627, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48629, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48631, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48636, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48639, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05955, maskMove58), (EN.Certificate.SharedKeys.v21974, maskMove34), (EN.Certificate.SharedKeys.v22420, maskMove35), (EN.Certificate.SharedKeys.v24309, maskMove36), (EN.Certificate.SharedKeys.v24393, maskMove37), (EN.Certificate.SharedKeys.v26045, maskMove9), (EN.Certificate.SharedKeys.v26256, maskMove10), (EN.Certificate.SharedKeys.v26807, maskMove11), (EN.Certificate.SharedKeys.v26951, maskMove12), (EN.Certificate.SharedKeys.v26045, maskMove38), (EN.Certificate.SharedKeys.v26256, maskMove39), (EN.Certificate.SharedKeys.v26807, maskMove40), (EN.Certificate.SharedKeys.v26951, maskMove41), (EN.Certificate.SharedKeys.v30344, maskMove13), (EN.Certificate.SharedKeys.v30384, maskMove14), (EN.Certificate.SharedKeys.v30799, maskMove15), (EN.Certificate.SharedKeys.v30848, maskMove16), (EN.Certificate.SharedKeys.v31647, maskMove42), (EN.Certificate.SharedKeys.v31689, maskMove43), (EN.Certificate.SharedKeys.v31689, maskMove44), (EN.Certificate.SharedKeys.v31728, maskMove45), (EN.Certificate.SharedKeys.v31766, maskMove25), (EN.Certificate.SharedKeys.v31835, maskMove26), (EN.Certificate.SharedKeys.v31835, maskMove27), (EN.Certificate.SharedKeys.v31895, maskMove28), (EN.Certificate.SharedKeys.v31766, maskMove46), (EN.Certificate.SharedKeys.v31835, maskMove47), (EN.Certificate.SharedKeys.v31835, maskMove48), (EN.Certificate.SharedKeys.v31895, maskMove49), (EN.Certificate.SharedKeys.v31926, maskMove29), (EN.Certificate.SharedKeys.v31981, maskMove30), (EN.Certificate.SharedKeys.v31981, maskMove31), (EN.Certificate.SharedKeys.v32029, maskMove32)]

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
  replayPatternAt 3 ⟨191, (0, 4), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-731583) 67108864, #[(⟨5, 191, 3, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 191, 3, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 639, 3, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 5, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1791, 4, 6, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1791, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5887, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5919, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 4, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6015, 4, 10, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6015, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02385, maskMove64), (EN.Certificate.SharedKeys.v04681, maskMove65), (EN.Certificate.SharedKeys.v06950, maskMove66), (EN.Certificate.SharedKeys.v06950, maskMove67), (EN.Certificate.SharedKeys.v09446, maskMove68), (EN.Certificate.SharedKeys.v06964, maskMove69), (EN.Certificate.SharedKeys.v09453, maskMove70), (EN.Certificate.SharedKeys.v09453, maskMove71), (EN.Certificate.SharedKeys.v12268, maskMove72), (EN.Certificate.SharedKeys.v12467, maskMove73), (EN.Certificate.SharedKeys.v13308, maskMove74), (EN.Certificate.SharedKeys.v13308, maskMove75), (EN.Certificate.SharedKeys.v14230, maskMove76), (EN.Certificate.SharedKeys.v13316, maskMove77), (EN.Certificate.SharedKeys.v14237, maskMove78), (EN.Certificate.SharedKeys.v14237, maskMove79), (EN.Certificate.SharedKeys.v14477, maskMove80)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 4), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-2609105) 67108864, #[(⟨5, 191, 3, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 191, 3, 4, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 759, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 6, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1791, 4, 6, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 5879, 4, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5887, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5950, 4, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 10, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6015, 4, 10, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6142, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02377, maskMove64), (EN.Certificate.SharedKeys.v05962, maskMove81), (EN.Certificate.SharedKeys.v06964, maskMove69), (EN.Certificate.SharedKeys.v09018, maskMove82), (EN.Certificate.SharedKeys.v09453, maskMove70), (EN.Certificate.SharedKeys.v09018, maskMove83), (EN.Certificate.SharedKeys.v09453, maskMove71), (EN.Certificate.SharedKeys.v12189, maskMove84), (EN.Certificate.SharedKeys.v12268, maskMove72), (EN.Certificate.SharedKeys.v13124, maskMove85), (EN.Certificate.SharedKeys.v13316, maskMove77), (EN.Certificate.SharedKeys.v13961, maskMove86), (EN.Certificate.SharedKeys.v14237, maskMove78), (EN.Certificate.SharedKeys.v13961, maskMove87), (EN.Certificate.SharedKeys.v14237, maskMove79), (EN.Certificate.SharedKeys.v14385, maskMove88), (EN.Certificate.SharedKeys.v14477, maskMove80)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 4), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-217417) 33554432, #[(⟨5, 191, 3, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 191, 3, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 759, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 4, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 4, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 4, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 4, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5887, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5950, 2, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 4, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 4, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02380, maskMove89), (EN.Certificate.SharedKeys.v05937, maskMove90), (EN.Certificate.SharedKeys.v06950, maskMove66), (EN.Certificate.SharedKeys.v09011, maskMove91), (EN.Certificate.SharedKeys.v09446, maskMove68), (EN.Certificate.SharedKeys.v09018, maskMove82), (EN.Certificate.SharedKeys.v09453, maskMove70), (EN.Certificate.SharedKeys.v12189, maskMove84), (EN.Certificate.SharedKeys.v12268, maskMove72), (EN.Certificate.SharedKeys.v13077, maskMove92), (EN.Certificate.SharedKeys.v13308, maskMove74), (EN.Certificate.SharedKeys.v13954, maskMove93), (EN.Certificate.SharedKeys.v14230, maskMove76), (EN.Certificate.SharedKeys.v13961, maskMove86), (EN.Certificate.SharedKeys.v14237, maskMove78), (EN.Certificate.SharedKeys.v14385, maskMove88), (EN.Certificate.SharedKeys.v14477, maskMove80)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-217417) 33554432, #[(⟨5, 191, 3, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 191, 3, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 759, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 4, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 4, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 4, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 4, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5887, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5950, 2, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 4, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 4, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 4), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (14117) 16777216, #[(⟨5, 191, 3, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 191, 3, 4, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 5873, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5919, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5950, 4, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 5, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5951, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6014, 4, 10, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6015, 4, 10, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6014, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02376, maskMove64), (EN.Certificate.SharedKeys.v11961, maskMove94), (EN.Certificate.SharedKeys.v12467, maskMove73), (EN.Certificate.SharedKeys.v13077, maskMove92), (EN.Certificate.SharedKeys.v13308, maskMove74), (EN.Certificate.SharedKeys.v13077, maskMove95), (EN.Certificate.SharedKeys.v13308, maskMove75), (EN.Certificate.SharedKeys.v13954, maskMove93), (EN.Certificate.SharedKeys.v14230, maskMove76), (EN.Certificate.SharedKeys.v13124, maskMove85), (EN.Certificate.SharedKeys.v13316, maskMove77), (EN.Certificate.SharedKeys.v13961, maskMove86), (EN.Certificate.SharedKeys.v14237, maskMove78), (EN.Certificate.SharedKeys.v13961, maskMove87), (EN.Certificate.SharedKeys.v14237, maskMove79), (EN.Certificate.SharedKeys.v14385, maskMove88), (EN.Certificate.SharedKeys.v14477, maskMove80)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨759, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-779831) 67108864, #[(⟨6, 759, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7151, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39663, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39919, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48047, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48109, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48631, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48637, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05963, maskMove33), (EN.Certificate.SharedKeys.v16502, maskMove59), (EN.Certificate.SharedKeys.v17275, maskMove60), (EN.Certificate.SharedKeys.v18595, maskMove2), (EN.Certificate.SharedKeys.v19377, maskMove4), (EN.Certificate.SharedKeys.v18595, maskMove61), (EN.Certificate.SharedKeys.v19377, maskMove62), (EN.Certificate.SharedKeys.v22639, maskMove6), (EN.Certificate.SharedKeys.v23196, maskMove8), (EN.Certificate.SharedKeys.v22423, maskMove35), (EN.Certificate.SharedKeys.v24395, maskMove37), (EN.Certificate.SharedKeys.v26259, maskMove10), (EN.Certificate.SharedKeys.v26954, maskMove12), (EN.Certificate.SharedKeys.v26259, maskMove39), (EN.Certificate.SharedKeys.v26954, maskMove41), (EN.Certificate.SharedKeys.v30385, maskMove14), (EN.Certificate.SharedKeys.v30849, maskMove16), (EN.Certificate.SharedKeys.v24317, maskMove51), (EN.Certificate.SharedKeys.v24408, maskMove53), (EN.Certificate.SharedKeys.v26832, maskMove18), (EN.Certificate.SharedKeys.v26976, maskMove20), (EN.Certificate.SharedKeys.v26832, maskMove55), (EN.Certificate.SharedKeys.v26976, maskMove57), (EN.Certificate.SharedKeys.v30819, maskMove22), (EN.Certificate.SharedKeys.v30863, maskMove24), (EN.Certificate.SharedKeys.v31690, maskMove43), (EN.Certificate.SharedKeys.v31729, maskMove45), (EN.Certificate.SharedKeys.v31836, maskMove26), (EN.Certificate.SharedKeys.v31896, maskMove28), (EN.Certificate.SharedKeys.v31836, maskMove47), (EN.Certificate.SharedKeys.v31896, maskMove49), (EN.Certificate.SharedKeys.v31982, maskMove30), (EN.Certificate.SharedKeys.v32030, maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06608
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06624

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 4
  source := 759
  destination := 759
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 5
  source := 3543
  destination := 2551
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 3575
  destination := 3055
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 19927
  destination := 6895
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 19959
  destination := 7151
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 134615
  destination := 6895
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 134647
  destination := 7151
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 150999
  destination := 39663
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 151031
  destination := 39919
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 527831
  destination := 41965
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 527863
  destination := 41967
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 544215
  destination := 44013
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 544247
  destination := 44015
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 658903
  destination := 44013
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 658935
  destination := 44015
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 675287
  destination := 48109
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 675319
  destination := 48111
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1052119
  destination := 39550
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1052151
  destination := 41967
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1068503
  destination := 43895
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1068535
  destination := 44015
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1183191
  destination := 43895
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1183223
  destination := 44015
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1199575
  destination := 48047
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1199607
  destination := 48111
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1576407
  destination := 48625
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1576439
  destination := 48627
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1592791
  destination := 48629
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1592823
  destination := 48631
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1707479
  destination := 48629
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1707511
  destination := 48631
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1723863
  destination := 48637
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1723895
  destination := 48639
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 4
  source := 759
  destination := 759
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 18903
  destination := 6887
  witness := ⟨#[1, 2, 0, 3, 4, 5, 6], #[2, 0, 1, 3, 4, 5, 6]⟩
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
  source := 149975
  destination := 39655
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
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
  source := 543191
  destination := 43891
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 543223
  destination := 43895
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 674263
  destination := 48045
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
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
  source := 1067479
  destination := 43891
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1067511
  destination := 44013
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1198551
  destination := 48045
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1198583
  destination := 48109
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1591767
  destination := 48628
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1591799
  destination := 48629
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1722839
  destination := 48636
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1722871
  destination := 48637
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 526807
  destination := 39534
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 526839
  destination := 39550
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 657879
  destination := 43891
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 657911
  destination := 43895
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1575383
  destination := 48624
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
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
  source := 1706455
  destination := 48628
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1706487
  destination := 48629
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1051095
  destination := 39534
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1051127
  destination := 41965
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1182167
  destination := 43891
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1182199
  destination := 44013
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 3
  source := 439
  destination := 191
  witness := ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 3
  source := 447
  destination := 255
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 3
  source := 503
  destination := 255
  witness := ⟨#[2, 0, 1, 3, 4], #[1, 2, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 3
  source := 511
  destination := 511
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 3
  source := 951
  destination := 255
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 3
  source := 959
  destination := 511
  witness := ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 3
  source := 1015
  destination := 511
  witness := ⟨#[3, 0, 1, 2, 4], #[1, 2, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 3
  source := 1023
  destination := 1023
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 3
  source := 191
  destination := 191
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 3
  source := 255
  destination := 255
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 3
  source := 703
  destination := 255
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 3
  source := 767
  destination := 511
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 8815
  destination := 759
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 8831
  destination := 767
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 9071
  destination := 1783
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 9087
  destination := 1791
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 10863
  destination := 1783
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 10879
  destination := 1791
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 11119
  destination := 5879
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 11135
  destination := 5887
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 25199
  destination := 5950
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 25215
  destination := 5951
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 25455
  destination := 6014
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 25471
  destination := 6015
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 27247
  destination := 6014
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 27263
  destination := 6015
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 27503
  destination := 6142
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 27519
  destination := 6143
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 639
  destination := 639
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 895
  destination := 767
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 2687
  destination := 767
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 2943
  destination := 1791
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 17023
  destination := 5919
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 17279
  destination := 5951
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 19071
  destination := 5951
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 4
  source := 19327
  destination := 6015
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 3
  source := 191
  destination := 191
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 4
  source := 879
  destination := 759
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 4
  source := 2927
  destination := 1783
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 4
  source := 17263
  destination := 5950
  witness := ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 4
  source := 19311
  destination := 6014
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 4
  source := 17007
  destination := 5873
  witness := ⟨#[1, 2, 3, 4, 0, 5], #[4, 0, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 4
  source := 19055
  destination := 5950
  witness := ⟨#[2, 3, 0, 4, 1, 5], #[2, 4, 0, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 4
  source := 759
  destination := 759
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 5
  source := 2551
  destination := 2551
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 5
  source := 133623
  destination := 6895
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨759, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (36885) 67108864, #[(⟨6, 759, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7151, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39663, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39919, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48109, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48047, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48631, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48637, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05962, maskMove0), (EN.Certificate.SharedKeys.v16508, maskMove1), (EN.Certificate.SharedKeys.v17275, maskMove2), (EN.Certificate.SharedKeys.v18607, maskMove3), (EN.Certificate.SharedKeys.v19377, maskMove4), (EN.Certificate.SharedKeys.v18607, maskMove5), (EN.Certificate.SharedKeys.v19377, maskMove6), (EN.Certificate.SharedKeys.v22648, maskMove7), (EN.Certificate.SharedKeys.v23196, maskMove8), (EN.Certificate.SharedKeys.v24312, maskMove9), (EN.Certificate.SharedKeys.v24395, maskMove10), (EN.Certificate.SharedKeys.v26810, maskMove11), (EN.Certificate.SharedKeys.v26954, maskMove12), (EN.Certificate.SharedKeys.v26810, maskMove13), (EN.Certificate.SharedKeys.v26954, maskMove14), (EN.Certificate.SharedKeys.v30802, maskMove15), (EN.Certificate.SharedKeys.v30849, maskMove16), (EN.Certificate.SharedKeys.v22427, maskMove17), (EN.Certificate.SharedKeys.v24408, maskMove18), (EN.Certificate.SharedKeys.v26270, maskMove19), (EN.Certificate.SharedKeys.v26976, maskMove20), (EN.Certificate.SharedKeys.v26270, maskMove21), (EN.Certificate.SharedKeys.v26976, maskMove22), (EN.Certificate.SharedKeys.v30395, maskMove23), (EN.Certificate.SharedKeys.v30863, maskMove24), (EN.Certificate.SharedKeys.v31696, maskMove25), (EN.Certificate.SharedKeys.v31729, maskMove26), (EN.Certificate.SharedKeys.v31845, maskMove27), (EN.Certificate.SharedKeys.v31896, maskMove28), (EN.Certificate.SharedKeys.v31845, maskMove29), (EN.Certificate.SharedKeys.v31896, maskMove30), (EN.Certificate.SharedKeys.v31988, maskMove31), (EN.Certificate.SharedKeys.v32030, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨759, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (6603) 33554432, #[(⟨6, 759, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6887, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39919, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05961, maskMove33), (EN.Certificate.SharedKeys.v18383, maskMove34), (EN.Certificate.SharedKeys.v18595, maskMove35), (EN.Certificate.SharedKeys.v18607, maskMove3), (EN.Certificate.SharedKeys.v19377, maskMove4), (EN.Certificate.SharedKeys.v22516, maskMove36), (EN.Certificate.SharedKeys.v22639, maskMove37), (EN.Certificate.SharedKeys.v22648, maskMove7), (EN.Certificate.SharedKeys.v23196, maskMove8), (EN.Certificate.SharedKeys.v26046, maskMove38), (EN.Certificate.SharedKeys.v26259, maskMove39), (EN.Certificate.SharedKeys.v26810, maskMove11), (EN.Certificate.SharedKeys.v26954, maskMove12), (EN.Certificate.SharedKeys.v30347, maskMove40), (EN.Certificate.SharedKeys.v30385, maskMove41), (EN.Certificate.SharedKeys.v30802, maskMove15), (EN.Certificate.SharedKeys.v30849, maskMove16), (EN.Certificate.SharedKeys.v26055, maskMove42), (EN.Certificate.SharedKeys.v26832, maskMove43), (EN.Certificate.SharedKeys.v26270, maskMove19), (EN.Certificate.SharedKeys.v26976, maskMove20), (EN.Certificate.SharedKeys.v30358, maskMove44), (EN.Certificate.SharedKeys.v30819, maskMove45), (EN.Certificate.SharedKeys.v30395, maskMove23), (EN.Certificate.SharedKeys.v30863, maskMove24), (EN.Certificate.SharedKeys.v31767, maskMove46), (EN.Certificate.SharedKeys.v31836, maskMove47), (EN.Certificate.SharedKeys.v31845, maskMove27), (EN.Certificate.SharedKeys.v31896, maskMove28), (EN.Certificate.SharedKeys.v31927, maskMove48), (EN.Certificate.SharedKeys.v31982, maskMove49), (EN.Certificate.SharedKeys.v31988, maskMove31), (EN.Certificate.SharedKeys.v32030, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (6603) 33554432, #[(⟨6, 759, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6887, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39919, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨759, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-547315) 16777216, #[(⟨6, 759, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39534, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43895, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48045, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48629, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48629, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48631, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48636, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05960, maskMove0), (EN.Certificate.SharedKeys.v21977, maskMove50), (EN.Certificate.SharedKeys.v22423, maskMove51), (EN.Certificate.SharedKeys.v24312, maskMove9), (EN.Certificate.SharedKeys.v24395, maskMove10), (EN.Certificate.SharedKeys.v26046, maskMove38), (EN.Certificate.SharedKeys.v26259, maskMove39), (EN.Certificate.SharedKeys.v26810, maskMove11), (EN.Certificate.SharedKeys.v26954, maskMove12), (EN.Certificate.SharedKeys.v26046, maskMove52), (EN.Certificate.SharedKeys.v26259, maskMove53), (EN.Certificate.SharedKeys.v26810, maskMove13), (EN.Certificate.SharedKeys.v26954, maskMove14), (EN.Certificate.SharedKeys.v30347, maskMove40), (EN.Certificate.SharedKeys.v30385, maskMove41), (EN.Certificate.SharedKeys.v30802, maskMove15), (EN.Certificate.SharedKeys.v30849, maskMove16), (EN.Certificate.SharedKeys.v31648, maskMove54), (EN.Certificate.SharedKeys.v31690, maskMove55), (EN.Certificate.SharedKeys.v31696, maskMove25), (EN.Certificate.SharedKeys.v31729, maskMove26), (EN.Certificate.SharedKeys.v31767, maskMove46), (EN.Certificate.SharedKeys.v31836, maskMove47), (EN.Certificate.SharedKeys.v31845, maskMove27), (EN.Certificate.SharedKeys.v31896, maskMove28), (EN.Certificate.SharedKeys.v31767, maskMove56), (EN.Certificate.SharedKeys.v31836, maskMove57), (EN.Certificate.SharedKeys.v31845, maskMove29), (EN.Certificate.SharedKeys.v31896, maskMove30), (EN.Certificate.SharedKeys.v31927, maskMove48), (EN.Certificate.SharedKeys.v31982, maskMove49), (EN.Certificate.SharedKeys.v31988, maskMove31), (EN.Certificate.SharedKeys.v32030, maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex4 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨759, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-1119467) 67108864, #[(⟨6, 759, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39534, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43895, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48045, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48629, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48629, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48631, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48636, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05959, maskMove0), (EN.Certificate.SharedKeys.v21981, maskMove58), (EN.Certificate.SharedKeys.v24317, maskMove59), (EN.Certificate.SharedKeys.v22427, maskMove17), (EN.Certificate.SharedKeys.v24408, maskMove18), (EN.Certificate.SharedKeys.v26055, maskMove42), (EN.Certificate.SharedKeys.v26832, maskMove43), (EN.Certificate.SharedKeys.v26270, maskMove19), (EN.Certificate.SharedKeys.v26976, maskMove20), (EN.Certificate.SharedKeys.v26055, maskMove60), (EN.Certificate.SharedKeys.v26832, maskMove61), (EN.Certificate.SharedKeys.v26270, maskMove21), (EN.Certificate.SharedKeys.v26976, maskMove22), (EN.Certificate.SharedKeys.v30358, maskMove44), (EN.Certificate.SharedKeys.v30819, maskMove45), (EN.Certificate.SharedKeys.v30395, maskMove23), (EN.Certificate.SharedKeys.v30863, maskMove24), (EN.Certificate.SharedKeys.v31648, maskMove54), (EN.Certificate.SharedKeys.v31690, maskMove55), (EN.Certificate.SharedKeys.v31696, maskMove25), (EN.Certificate.SharedKeys.v31729, maskMove26), (EN.Certificate.SharedKeys.v31767, maskMove46), (EN.Certificate.SharedKeys.v31836, maskMove47), (EN.Certificate.SharedKeys.v31845, maskMove27), (EN.Certificate.SharedKeys.v31896, maskMove28), (EN.Certificate.SharedKeys.v31767, maskMove56), (EN.Certificate.SharedKeys.v31836, maskMove57), (EN.Certificate.SharedKeys.v31845, maskMove29), (EN.Certificate.SharedKeys.v31896, maskMove30), (EN.Certificate.SharedKeys.v31927, maskMove48), (EN.Certificate.SharedKeys.v31982, maskMove49), (EN.Certificate.SharedKeys.v31988, maskMove31), (EN.Certificate.SharedKeys.v32030, maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex5 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 2 ⟨63, (0, 1), (0, 1), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-2869993) 67108864, #[(⟨4, 63, 0, 0, #[0, 0, 1, 1]⟩, 1), (⟨4, 63, 0, 0, #[0, 0, 1, 2]⟩, -1), (⟨5, 191, 4, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 7, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 1, 0, 1, 0]⟩, -2), (⟨5, 511, 2, 2, #[0, 1, 1, 0, 0]⟩, -2), (⟨5, 511, 0, 0, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 1023, 0, 0, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00682, maskMove62), (EN.Certificate.SharedKeys.v02401, maskMove63), (EN.Certificate.SharedKeys.v03347, maskMove64), (EN.Certificate.SharedKeys.v03347, maskMove65), (EN.Certificate.SharedKeys.v03646, maskMove66), (EN.Certificate.SharedKeys.v03519, maskMove67), (EN.Certificate.SharedKeys.v03712, maskMove68), (EN.Certificate.SharedKeys.v03712, maskMove69), (EN.Certificate.SharedKeys.v03762, maskMove70)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-2869993) 67108864, #[(⟨4, 63, 0, 0, #[0, 0, 1, 1]⟩, 1), (⟨4, 63, 0, 0, #[0, 0, 1, 2]⟩, -1), (⟨5, 191, 4, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 7, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 1, 0, 1, 0]⟩, -2), (⟨5, 511, 2, 2, #[0, 1, 1, 0, 0]⟩, -2), (⟨5, 511, 0, 0, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 1023, 0, 0, #[0, 0, 0, 1, 1]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  replayPatternAt 2 ⟨63, (0, 1), (0, 1), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-503215) 67108864, #[(⟨4, 63, 0, 0, #[0, 0, 1, 1]⟩, 1), (⟨4, 63, 0, 0, #[0, 1, 1, 1]⟩, -1), (⟨5, 191, 0, 0, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 1, 0, 1, 0]⟩, -2), (⟨5, 511, 2, 2, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 255, 0, 0, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 511, 0, 0, #[0, 0, 1, 0, 1]⟩, -2), (⟨5, 1023, 0, 0, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00686, maskMove71), (EN.Certificate.SharedKeys.v02282, maskMove72), (EN.Certificate.SharedKeys.v03280, maskMove73), (EN.Certificate.SharedKeys.v03347, maskMove64), (EN.Certificate.SharedKeys.v03646, maskMove66), (EN.Certificate.SharedKeys.v03347, maskMove74), (EN.Certificate.SharedKeys.v03646, maskMove75), (EN.Certificate.SharedKeys.v03712, maskMove68), (EN.Certificate.SharedKeys.v03762, maskMove70)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-503215) 67108864, #[(⟨4, 63, 0, 0, #[0, 0, 1, 1]⟩, 1), (⟨4, 63, 0, 0, #[0, 1, 1, 1]⟩, -1), (⟨5, 191, 0, 0, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 1, 0, 1, 0]⟩, -2), (⟨5, 511, 2, 2, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 255, 0, 0, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 511, 0, 0, #[0, 0, 1, 0, 1]⟩, -2), (⟨5, 1023, 0, 0, #[0, 0, 0, 1, 1]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨191, (1, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-73775) 16777216, #[(⟨5, 191, 4, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 191, 4, 4, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 759, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1791, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 5879, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5887, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5950, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6015, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6142, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02393, maskMove72), (EN.Certificate.SharedKeys.v05967, maskMove76), (EN.Certificate.SharedKeys.v07009, maskMove77), (EN.Certificate.SharedKeys.v09052, maskMove78), (EN.Certificate.SharedKeys.v09472, maskMove79), (EN.Certificate.SharedKeys.v09052, maskMove80), (EN.Certificate.SharedKeys.v09472, maskMove81), (EN.Certificate.SharedKeys.v12201, maskMove82), (EN.Certificate.SharedKeys.v12273, maskMove83), (EN.Certificate.SharedKeys.v13138, maskMove84), (EN.Certificate.SharedKeys.v13386, maskMove85), (EN.Certificate.SharedKeys.v14041, maskMove86), (EN.Certificate.SharedKeys.v14317, maskMove87), (EN.Certificate.SharedKeys.v14041, maskMove88), (EN.Certificate.SharedKeys.v14317, maskMove89), (EN.Certificate.SharedKeys.v14391, maskMove90), (EN.Certificate.SharedKeys.v14483, maskMove91)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨191, (1, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-685881) 67108864, #[(⟨5, 191, 4, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 191, 4, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 639, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1791, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1791, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5887, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5919, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6015, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6015, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02401, maskMove72), (EN.Certificate.SharedKeys.v04686, maskMove92), (EN.Certificate.SharedKeys.v06969, maskMove93), (EN.Certificate.SharedKeys.v06969, maskMove94), (EN.Certificate.SharedKeys.v09458, maskMove95), (EN.Certificate.SharedKeys.v07009, maskMove77), (EN.Certificate.SharedKeys.v09472, maskMove79), (EN.Certificate.SharedKeys.v09472, maskMove81), (EN.Certificate.SharedKeys.v12273, maskMove83), (EN.Certificate.SharedKeys.v12508, maskMove96), (EN.Certificate.SharedKeys.v13365, maskMove97), (EN.Certificate.SharedKeys.v13365, maskMove98), (EN.Certificate.SharedKeys.v14303, maskMove99), (EN.Certificate.SharedKeys.v13386, maskMove85), (EN.Certificate.SharedKeys.v14317, maskMove87), (EN.Certificate.SharedKeys.v14317, maskMove89), (EN.Certificate.SharedKeys.v14483, maskMove91)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨191, (1, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-229549) 33554432, #[(⟨5, 191, 4, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 191, 4, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 759, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5887, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5950, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02396, maskMove100), (EN.Certificate.SharedKeys.v05908, maskMove101), (EN.Certificate.SharedKeys.v06969, maskMove93), (EN.Certificate.SharedKeys.v09031, maskMove102), (EN.Certificate.SharedKeys.v09458, maskMove95), (EN.Certificate.SharedKeys.v09052, maskMove78), (EN.Certificate.SharedKeys.v09472, maskMove79), (EN.Certificate.SharedKeys.v12201, maskMove82), (EN.Certificate.SharedKeys.v12273, maskMove83), (EN.Certificate.SharedKeys.v13057, maskMove103), (EN.Certificate.SharedKeys.v13365, maskMove97), (EN.Certificate.SharedKeys.v14027, maskMove104), (EN.Certificate.SharedKeys.v14303, maskMove99), (EN.Certificate.SharedKeys.v14041, maskMove86), (EN.Certificate.SharedKeys.v14317, maskMove87), (EN.Certificate.SharedKeys.v14391, maskMove90), (EN.Certificate.SharedKeys.v14483, maskMove91)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-229549) 33554432, #[(⟨5, 191, 4, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 191, 4, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 759, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5887, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5950, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨191, (1, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-934501) 67108864, #[(⟨5, 191, 4, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 191, 4, 4, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 5873, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5950, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5919, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6014, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 5951, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6015, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6014, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02392, maskMove72), (EN.Certificate.SharedKeys.v12009, maskMove105), (EN.Certificate.SharedKeys.v12508, maskMove96), (EN.Certificate.SharedKeys.v13057, maskMove103), (EN.Certificate.SharedKeys.v13365, maskMove97), (EN.Certificate.SharedKeys.v13057, maskMove106), (EN.Certificate.SharedKeys.v13365, maskMove98), (EN.Certificate.SharedKeys.v14027, maskMove104), (EN.Certificate.SharedKeys.v14303, maskMove99), (EN.Certificate.SharedKeys.v13138, maskMove84), (EN.Certificate.SharedKeys.v13386, maskMove85), (EN.Certificate.SharedKeys.v14041, maskMove86), (EN.Certificate.SharedKeys.v14317, maskMove87), (EN.Certificate.SharedKeys.v14041, maskMove88), (EN.Certificate.SharedKeys.v14317, maskMove89), (EN.Certificate.SharedKeys.v14391, maskMove90), (EN.Certificate.SharedKeys.v14483, maskMove91)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex4 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨759, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-166159) 67108864, #[(⟨6, 759, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7151, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39663, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39919, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43895, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48047, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 41965, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48109, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48631, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48637, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05967, maskMove107), (EN.Certificate.SharedKeys.v16509, maskMove108), (EN.Certificate.SharedKeys.v17276, maskMove2), (EN.Certificate.SharedKeys.v18609, maskMove35), (EN.Certificate.SharedKeys.v19378, maskMove4), (EN.Certificate.SharedKeys.v18609, maskMove109), (EN.Certificate.SharedKeys.v19378, maskMove6), (EN.Certificate.SharedKeys.v22650, maskMove37), (EN.Certificate.SharedKeys.v23197, maskMove8), (EN.Certificate.SharedKeys.v22434, maskMove51), (EN.Certificate.SharedKeys.v24411, maskMove10), (EN.Certificate.SharedKeys.v26279, maskMove39), (EN.Certificate.SharedKeys.v26982, maskMove12), (EN.Certificate.SharedKeys.v26279, maskMove53), (EN.Certificate.SharedKeys.v26982, maskMove14), (EN.Certificate.SharedKeys.v30396, maskMove41), (EN.Certificate.SharedKeys.v30864, maskMove16), (EN.Certificate.SharedKeys.v24324, maskMove59), (EN.Certificate.SharedKeys.v24411, maskMove18), (EN.Certificate.SharedKeys.v26838, maskMove43), (EN.Certificate.SharedKeys.v26982, maskMove20), (EN.Certificate.SharedKeys.v26838, maskMove61), (EN.Certificate.SharedKeys.v26982, maskMove22), (EN.Certificate.SharedKeys.v30826, maskMove45), (EN.Certificate.SharedKeys.v30864, maskMove24), (EN.Certificate.SharedKeys.v31697, maskMove55), (EN.Certificate.SharedKeys.v31730, maskMove26), (EN.Certificate.SharedKeys.v31846, maskMove47), (EN.Certificate.SharedKeys.v31897, maskMove28), (EN.Certificate.SharedKeys.v31846, maskMove57), (EN.Certificate.SharedKeys.v31897, maskMove30), (EN.Certificate.SharedKeys.v31989, maskMove49), (EN.Certificate.SharedKeys.v32031, maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨759, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-166159) 67108864, #[(⟨6, 759, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7151, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39663, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39919, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48109, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39550, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48047, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48631, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48637, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05967, maskMove107), (EN.Certificate.SharedKeys.v16509, maskMove108), (EN.Certificate.SharedKeys.v17276, maskMove2), (EN.Certificate.SharedKeys.v18609, maskMove35), (EN.Certificate.SharedKeys.v19378, maskMove4), (EN.Certificate.SharedKeys.v18609, maskMove109), (EN.Certificate.SharedKeys.v19378, maskMove6), (EN.Certificate.SharedKeys.v22650, maskMove37), (EN.Certificate.SharedKeys.v23197, maskMove8), (EN.Certificate.SharedKeys.v22434, maskMove51), (EN.Certificate.SharedKeys.v24411, maskMove10), (EN.Certificate.SharedKeys.v26279, maskMove39), (EN.Certificate.SharedKeys.v26982, maskMove12), (EN.Certificate.SharedKeys.v26279, maskMove53), (EN.Certificate.SharedKeys.v26982, maskMove14), (EN.Certificate.SharedKeys.v30396, maskMove41), (EN.Certificate.SharedKeys.v30864, maskMove16), (EN.Certificate.SharedKeys.v24324, maskMove59), (EN.Certificate.SharedKeys.v24411, maskMove18), (EN.Certificate.SharedKeys.v26838, maskMove43), (EN.Certificate.SharedKeys.v26982, maskMove20), (EN.Certificate.SharedKeys.v26838, maskMove61), (EN.Certificate.SharedKeys.v26982, maskMove22), (EN.Certificate.SharedKeys.v30826, maskMove45), (EN.Certificate.SharedKeys.v30864, maskMove24), (EN.Certificate.SharedKeys.v31697, maskMove55), (EN.Certificate.SharedKeys.v31730, maskMove26), (EN.Certificate.SharedKeys.v31846, maskMove47), (EN.Certificate.SharedKeys.v31897, maskMove28), (EN.Certificate.SharedKeys.v31846, maskMove57), (EN.Certificate.SharedKeys.v31897, maskMove30), (EN.Certificate.SharedKeys.v31989, maskMove49), (EN.Certificate.SharedKeys.v32031, maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06624
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06640

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 4
  source := 759
  destination := 759
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 5
  source := 18903
  destination := 6887
  witness := ⟨#[1, 2, 0, 3, 4, 5, 6], #[2, 0, 1, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 18935
  destination := 6895
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 19927
  destination := 6895
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 19959
  destination := 7151
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 149975
  destination := 39655
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 150007
  destination := 39663
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 150999
  destination := 39663
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 151031
  destination := 39919
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 543191
  destination := 43891
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 543223
  destination := 43895
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 544215
  destination := 44013
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 544247
  destination := 44015
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 674263
  destination := 48045
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 674295
  destination := 48047
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 675287
  destination := 48109
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 675319
  destination := 48111
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1067479
  destination := 43891
  witness := ⟨#[2, 0, 1, 5, 6, 3, 4], #[1, 2, 0, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1067511
  destination := 44013
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1068503
  destination := 43895
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1068535
  destination := 44015
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1198551
  destination := 48045
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1198583
  destination := 48109
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1199575
  destination := 48047
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1199607
  destination := 48111
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1591767
  destination := 48628
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1591799
  destination := 48629
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1592791
  destination := 48629
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1592823
  destination := 48631
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1722839
  destination := 48636
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1722871
  destination := 48637
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1723863
  destination := 48637
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1723895
  destination := 48639
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 4
  source := 759
  destination := 759
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 526807
  destination := 39534
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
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
  source := 527831
  destination := 41965
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 527863
  destination := 41967
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 657879
  destination := 43891
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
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
  source := 658903
  destination := 44013
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 658935
  destination := 44015
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1575383
  destination := 48624
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1575415
  destination := 48625
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1576407
  destination := 48625
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1576439
  destination := 48627
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1706455
  destination := 48628
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1706487
  destination := 48629
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1707479
  destination := 48629
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1707511
  destination := 48631
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 3
  source := 185
  destination := 185
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 4
  source := 17001
  destination := 760
  witness := ⟨#[4, 1, 2, 3, 0, 5], #[4, 1, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 4
  source := 17017
  destination := 5907
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 4
  source := 17257
  destination := 926
  witness := ⟨#[4, 0, 2, 3, 1, 5], #[1, 4, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 4
  source := 17273
  destination := 5911
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 19049
  destination := 1881
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 4
  source := 19065
  destination := 5941
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 4
  source := 19305
  destination := 1885
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 19321
  destination := 5943
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 25193
  destination := 1881
  witness := ⟨#[3, 1, 5, 0, 2, 4], #[3, 1, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 25209
  destination := 5941
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 25449
  destination := 1885
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 25465
  destination := 5943
  witness := ⟨#[1, 2, 4, 3, 5, 0], #[5, 0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 27241
  destination := 5948
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 27257
  destination := 5949
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 27497
  destination := 5950
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 27513
  destination := 5951
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 873
  destination := 663
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 889
  destination := 761
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 2921
  destination := 923
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 2937
  destination := 1781
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 9065
  destination := 923
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 9081
  destination := 1781
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 11113
  destination := 5873
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 11129
  destination := 5875
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 3
  source := 185
  destination := 185
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 2665
  destination := 694
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 2681
  destination := 762
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 10857
  destination := 1780
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 10873
  destination := 1788
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 633
  destination := 633
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 8825
  destination := 762
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 760
  destination := 760
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 2552
  destination := 2552
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 3576
  destination := 3064
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 18936
  destination := 6904
  witness := ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 19960
  destination := 7156
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 133624
  destination := 6904
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 134648
  destination := 7156
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 150008
  destination := 39672
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 151032
  destination := 39922
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 526840
  destination := 39537
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 527864
  destination := 41964
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 543224
  destination := 43884
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 544248
  destination := 44012
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 657912
  destination := 43884
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 658936
  destination := 44012
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 674296
  destination := 48049
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 675320
  destination := 48113
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 1051128
  destination := 42418
  witness := ⟨#[0, 1, 3, 4, 6, 2, 5], #[0, 1, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 1052152
  destination := 42422
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 5
  source := 1067512
  destination := 44466
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 5
  source := 1068536
  destination := 44470
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 5
  source := 1182200
  destination := 44466
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 5
  source := 1183224
  destination := 44470
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 5
  source := 1198584
  destination := 48561
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 5
  source := 1199608
  destination := 48625
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 5
  source := 1575416
  destination := 48689
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 5
  source := 1576440
  destination := 48691
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 5
  source := 1591800
  destination := 48693
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 5
  source := 1592824
  destination := 48695
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 5
  source := 1706488
  destination := 48693
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 5
  source := 1707512
  destination := 48695
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 5
  source := 1722872
  destination := 48701
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 5
  source := 1723896
  destination := 48703
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove115 : CheckedMaskMove where
  level := 5
  source := 3544
  destination := 2862
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove116 : CheckedMaskMove where
  level := 5
  source := 19928
  destination := 7152
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove117 : CheckedMaskMove where
  level := 5
  source := 134616
  destination := 7152
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove118 : CheckedMaskMove where
  level := 5
  source := 151000
  destination := 39920
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove119 : CheckedMaskMove where
  level := 5
  source := 527832
  destination := 41954
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove120 : CheckedMaskMove where
  level := 5
  source := 544216
  destination := 44008
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove121 : CheckedMaskMove where
  level := 5
  source := 658904
  destination := 44008
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove122 : CheckedMaskMove where
  level := 5
  source := 675288
  destination := 48112
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove123 : CheckedMaskMove where
  level := 5
  source := 1052120
  destination := 42108
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove124 : CheckedMaskMove where
  level := 5
  source := 1068504
  destination := 44342
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove125 : CheckedMaskMove where
  level := 5
  source := 1183192
  destination := 44342
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove126 : CheckedMaskMove where
  level := 5
  source := 1199576
  destination := 48624
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove127 : CheckedMaskMove where
  level := 5
  source := 1576408
  destination := 48690
  witness := ⟨#[6, 2, 3, 4, 0, 1, 5], #[4, 5, 1, 2, 3, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove128 : CheckedMaskMove where
  level := 5
  source := 1592792
  destination := 48694
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove129 : CheckedMaskMove where
  level := 5
  source := 1707480
  destination := 48694
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove130 : CheckedMaskMove where
  level := 5
  source := 1723864
  destination := 48702
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove131 : CheckedMaskMove where
  level := 4
  source := 760
  destination := 760
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove132 : CheckedMaskMove where
  level := 5
  source := 18904
  destination := 6826
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove133 : CheckedMaskMove where
  level := 5
  source := 149976
  destination := 39664
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove134 : CheckedMaskMove where
  level := 5
  source := 543192
  destination := 42220
  witness := ⟨#[2, 3, 0, 4, 1, 5, 6], #[2, 4, 0, 1, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove135 : CheckedMaskMove where
  level := 5
  source := 674264
  destination := 48048
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove136 : CheckedMaskMove where
  level := 5
  source := 1067480
  destination := 44337
  witness := ⟨#[2, 0, 1, 6, 5, 3, 4], #[1, 2, 0, 5, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove137 : CheckedMaskMove where
  level := 5
  source := 1198552
  destination := 48560
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove138 : CheckedMaskMove where
  level := 5
  source := 1591768
  destination := 48692
  witness := ⟨#[6, 3, 2, 4, 0, 1, 5], #[4, 5, 2, 1, 3, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove139 : CheckedMaskMove where
  level := 5
  source := 1722840
  destination := 48700
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove140 : CheckedMaskMove where
  level := 5
  source := 526808
  destination := 39459
  witness := ⟨#[1, 2, 3, 4, 0, 5, 6], #[4, 0, 1, 2, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove141 : CheckedMaskMove where
  level := 5
  source := 657880
  destination := 42220
  witness := ⟨#[2, 3, 4, 0, 1, 5, 6], #[3, 4, 0, 1, 2, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove142 : CheckedMaskMove where
  level := 5
  source := 1575384
  destination := 40498
  witness := ⟨#[5, 2, 3, 4, 0, 1, 6], #[4, 5, 1, 2, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove143 : CheckedMaskMove where
  level := 5
  source := 1706456
  destination := 48692
  witness := ⟨#[6, 3, 4, 2, 0, 1, 5], #[4, 5, 3, 1, 2, 6, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove144 : CheckedMaskMove where
  level := 5
  source := 1051096
  destination := 39536
  witness := ⟨#[5, 2, 3, 4, 1, 0, 6], #[5, 4, 1, 2, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove145 : CheckedMaskMove where
  level := 5
  source := 1182168
  destination := 44337
  witness := ⟨#[2, 0, 6, 1, 5, 3, 4], #[1, 3, 0, 5, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨759, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (22899) 16777216, #[(⟨6, 759, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6887, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7151, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39919, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43895, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48045, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48047, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48109, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48111, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48628, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48631, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48639, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05966, maskMove0), (EN.Certificate.SharedKeys.v18380, maskMove1), (EN.Certificate.SharedKeys.v18609, maskMove2), (EN.Certificate.SharedKeys.v18609, maskMove3), (EN.Certificate.SharedKeys.v19378, maskMove4), (EN.Certificate.SharedKeys.v22518, maskMove5), (EN.Certificate.SharedKeys.v22650, maskMove6), (EN.Certificate.SharedKeys.v22650, maskMove7), (EN.Certificate.SharedKeys.v23197, maskMove8), (EN.Certificate.SharedKeys.v26057, maskMove9), (EN.Certificate.SharedKeys.v26279, maskMove10), (EN.Certificate.SharedKeys.v26838, maskMove11), (EN.Certificate.SharedKeys.v26982, maskMove12), (EN.Certificate.SharedKeys.v30365, maskMove13), (EN.Certificate.SharedKeys.v30396, maskMove14), (EN.Certificate.SharedKeys.v30826, maskMove15), (EN.Certificate.SharedKeys.v30864, maskMove16), (EN.Certificate.SharedKeys.v26057, maskMove17), (EN.Certificate.SharedKeys.v26838, maskMove18), (EN.Certificate.SharedKeys.v26279, maskMove19), (EN.Certificate.SharedKeys.v26982, maskMove20), (EN.Certificate.SharedKeys.v30365, maskMove21), (EN.Certificate.SharedKeys.v30826, maskMove22), (EN.Certificate.SharedKeys.v30396, maskMove23), (EN.Certificate.SharedKeys.v30864, maskMove24), (EN.Certificate.SharedKeys.v31768, maskMove25), (EN.Certificate.SharedKeys.v31846, maskMove26), (EN.Certificate.SharedKeys.v31846, maskMove27), (EN.Certificate.SharedKeys.v31897, maskMove28), (EN.Certificate.SharedKeys.v31928, maskMove29), (EN.Certificate.SharedKeys.v31989, maskMove30), (EN.Certificate.SharedKeys.v31989, maskMove31), (EN.Certificate.SharedKeys.v32031, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (22899) 16777216, #[(⟨6, 759, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6887, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7151, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39919, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43895, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48045, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48047, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48109, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48111, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48628, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48631, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48639, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨759, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (35455) 67108864, #[(⟨6, 759, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39534, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43895, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48045, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48627, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48629, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48631, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48636, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48639, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05965, maskMove33), (EN.Certificate.SharedKeys.v21988, maskMove34), (EN.Certificate.SharedKeys.v22434, maskMove35), (EN.Certificate.SharedKeys.v24324, maskMove36), (EN.Certificate.SharedKeys.v24411, maskMove37), (EN.Certificate.SharedKeys.v26057, maskMove9), (EN.Certificate.SharedKeys.v26279, maskMove10), (EN.Certificate.SharedKeys.v26838, maskMove11), (EN.Certificate.SharedKeys.v26982, maskMove12), (EN.Certificate.SharedKeys.v26057, maskMove38), (EN.Certificate.SharedKeys.v26279, maskMove39), (EN.Certificate.SharedKeys.v26838, maskMove40), (EN.Certificate.SharedKeys.v26982, maskMove41), (EN.Certificate.SharedKeys.v30365, maskMove13), (EN.Certificate.SharedKeys.v30396, maskMove14), (EN.Certificate.SharedKeys.v30826, maskMove15), (EN.Certificate.SharedKeys.v30864, maskMove16), (EN.Certificate.SharedKeys.v31649, maskMove42), (EN.Certificate.SharedKeys.v31697, maskMove43), (EN.Certificate.SharedKeys.v31697, maskMove44), (EN.Certificate.SharedKeys.v31730, maskMove45), (EN.Certificate.SharedKeys.v31768, maskMove25), (EN.Certificate.SharedKeys.v31846, maskMove26), (EN.Certificate.SharedKeys.v31846, maskMove27), (EN.Certificate.SharedKeys.v31897, maskMove28), (EN.Certificate.SharedKeys.v31768, maskMove46), (EN.Certificate.SharedKeys.v31846, maskMove47), (EN.Certificate.SharedKeys.v31846, maskMove48), (EN.Certificate.SharedKeys.v31897, maskMove49), (EN.Certificate.SharedKeys.v31928, maskMove29), (EN.Certificate.SharedKeys.v31989, maskMove30), (EN.Certificate.SharedKeys.v31989, maskMove31), (EN.Certificate.SharedKeys.v32031, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex4 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨759, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (35455) 67108864, #[(⟨6, 759, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39534, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43895, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48045, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48627, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48629, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48631, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48636, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48639, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05965, maskMove33), (EN.Certificate.SharedKeys.v21988, maskMove34), (EN.Certificate.SharedKeys.v22434, maskMove35), (EN.Certificate.SharedKeys.v24324, maskMove36), (EN.Certificate.SharedKeys.v24411, maskMove37), (EN.Certificate.SharedKeys.v26057, maskMove9), (EN.Certificate.SharedKeys.v26279, maskMove10), (EN.Certificate.SharedKeys.v26838, maskMove11), (EN.Certificate.SharedKeys.v26982, maskMove12), (EN.Certificate.SharedKeys.v26057, maskMove38), (EN.Certificate.SharedKeys.v26279, maskMove39), (EN.Certificate.SharedKeys.v26838, maskMove40), (EN.Certificate.SharedKeys.v26982, maskMove41), (EN.Certificate.SharedKeys.v30365, maskMove13), (EN.Certificate.SharedKeys.v30396, maskMove14), (EN.Certificate.SharedKeys.v30826, maskMove15), (EN.Certificate.SharedKeys.v30864, maskMove16), (EN.Certificate.SharedKeys.v31649, maskMove42), (EN.Certificate.SharedKeys.v31697, maskMove43), (EN.Certificate.SharedKeys.v31697, maskMove44), (EN.Certificate.SharedKeys.v31730, maskMove45), (EN.Certificate.SharedKeys.v31768, maskMove25), (EN.Certificate.SharedKeys.v31846, maskMove26), (EN.Certificate.SharedKeys.v31846, maskMove27), (EN.Certificate.SharedKeys.v31897, maskMove28), (EN.Certificate.SharedKeys.v31768, maskMove46), (EN.Certificate.SharedKeys.v31846, maskMove47), (EN.Certificate.SharedKeys.v31846, maskMove48), (EN.Certificate.SharedKeys.v31897, maskMove49), (EN.Certificate.SharedKeys.v31928, maskMove29), (EN.Certificate.SharedKeys.v31989, maskMove30), (EN.Certificate.SharedKeys.v31989, maskMove31), (EN.Certificate.SharedKeys.v32031, maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex4 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-2241387) 33554432, #[(⟨5, 185, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 185, 3, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 760, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1885, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 5948, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5907, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5943, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5949, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01903, maskMove50), (EN.Certificate.SharedKeys.v05973, maskMove51), (EN.Certificate.SharedKeys.v12290, maskMove52), (EN.Certificate.SharedKeys.v07279, maskMove53), (EN.Certificate.SharedKeys.v12436, maskMove54), (EN.Certificate.SharedKeys.v09604, maskMove55), (EN.Certificate.SharedKeys.v12567, maskMove56), (EN.Certificate.SharedKeys.v10048, maskMove57), (EN.Certificate.SharedKeys.v12736, maskMove58), (EN.Certificate.SharedKeys.v09604, maskMove59), (EN.Certificate.SharedKeys.v12567, maskMove60), (EN.Certificate.SharedKeys.v10048, maskMove61), (EN.Certificate.SharedKeys.v12736, maskMove62), (EN.Certificate.SharedKeys.v12819, maskMove63), (EN.Certificate.SharedKeys.v12986, maskMove64), (EN.Certificate.SharedKeys.v13128, maskMove65), (EN.Certificate.SharedKeys.v13345, maskMove66)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-27693) 524288, #[(⟨5, 185, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 185, 3, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 663, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 926, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1885, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 5873, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 761, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5911, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5943, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5875, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01909, maskMove50), (EN.Certificate.SharedKeys.v04836, maskMove67), (EN.Certificate.SharedKeys.v06138, maskMove68), (EN.Certificate.SharedKeys.v07211, maskMove69), (EN.Certificate.SharedKeys.v08762, maskMove70), (EN.Certificate.SharedKeys.v07211, maskMove71), (EN.Certificate.SharedKeys.v08762, maskMove72), (EN.Certificate.SharedKeys.v11966, maskMove73), (EN.Certificate.SharedKeys.v12063, maskMove74), (EN.Certificate.SharedKeys.v07279, maskMove53), (EN.Certificate.SharedKeys.v12436, maskMove54), (EN.Certificate.SharedKeys.v10048, maskMove57), (EN.Certificate.SharedKeys.v12736, maskMove58), (EN.Certificate.SharedKeys.v10048, maskMove61), (EN.Certificate.SharedKeys.v12736, maskMove62), (EN.Certificate.SharedKeys.v13128, maskMove65), (EN.Certificate.SharedKeys.v13345, maskMove66)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-315071) 16777216, #[(⟨5, 185, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 185, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 694, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5873, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5941, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1788, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01905, maskMove75), (EN.Certificate.SharedKeys.v05194, maskMove76), (EN.Certificate.SharedKeys.v06299, maskMove77), (EN.Certificate.SharedKeys.v07211, maskMove69), (EN.Certificate.SharedKeys.v08762, maskMove70), (EN.Certificate.SharedKeys.v08571, maskMove78), (EN.Certificate.SharedKeys.v09126, maskMove79), (EN.Certificate.SharedKeys.v11966, maskMove73), (EN.Certificate.SharedKeys.v12063, maskMove74), (EN.Certificate.SharedKeys.v09604, maskMove55), (EN.Certificate.SharedKeys.v12567, maskMove56), (EN.Certificate.SharedKeys.v10048, maskMove57), (EN.Certificate.SharedKeys.v12736, maskMove58), (EN.Certificate.SharedKeys.v12819, maskMove63), (EN.Certificate.SharedKeys.v12986, maskMove64), (EN.Certificate.SharedKeys.v13128, maskMove65), (EN.Certificate.SharedKeys.v13345, maskMove66)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-315071) 16777216, #[(⟨5, 185, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 185, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 694, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1881, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 923, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5948, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5873, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5950, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 762, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5941, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1788, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 4), (0, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-3555061) 67108864, #[(⟨5, 185, 3, 3, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 185, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 633, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5907, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5911, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 762, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5941, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1781, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5943, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1788, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5875, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01913, maskMove50), (EN.Certificate.SharedKeys.v04516, maskMove80), (EN.Certificate.SharedKeys.v06138, maskMove68), (EN.Certificate.SharedKeys.v06299, maskMove77), (EN.Certificate.SharedKeys.v08762, maskMove70), (EN.Certificate.SharedKeys.v06299, maskMove81), (EN.Certificate.SharedKeys.v08762, maskMove72), (EN.Certificate.SharedKeys.v09126, maskMove79), (EN.Certificate.SharedKeys.v12063, maskMove74), (EN.Certificate.SharedKeys.v12290, maskMove52), (EN.Certificate.SharedKeys.v12436, maskMove54), (EN.Certificate.SharedKeys.v12567, maskMove56), (EN.Certificate.SharedKeys.v12736, maskMove58), (EN.Certificate.SharedKeys.v12567, maskMove60), (EN.Certificate.SharedKeys.v12736, maskMove62), (EN.Certificate.SharedKeys.v12986, maskMove64), (EN.Certificate.SharedKeys.v13345, maskMove66)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨760, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (417077) 67108864, #[(⟨6, 760, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2552, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39672, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44012, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48049, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42418, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44470, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48561, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48701, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05973, maskMove82), (EN.Certificate.SharedKeys.v16510, maskMove83), (EN.Certificate.SharedKeys.v17277, maskMove84), (EN.Certificate.SharedKeys.v18612, maskMove85), (EN.Certificate.SharedKeys.v19514, maskMove86), (EN.Certificate.SharedKeys.v18612, maskMove87), (EN.Certificate.SharedKeys.v19514, maskMove88), (EN.Certificate.SharedKeys.v22892, maskMove89), (EN.Certificate.SharedKeys.v23249, maskMove90), (EN.Certificate.SharedKeys.v22050, maskMove91), (EN.Certificate.SharedKeys.v24268, maskMove92), (EN.Certificate.SharedKeys.v25838, maskMove93), (EN.Certificate.SharedKeys.v26728, maskMove94), (EN.Certificate.SharedKeys.v25838, maskMove95), (EN.Certificate.SharedKeys.v26728, maskMove96), (EN.Certificate.SharedKeys.v30425, maskMove97), (EN.Certificate.SharedKeys.v30900, maskMove98), (EN.Certificate.SharedKeys.v25132, maskMove99), (EN.Certificate.SharedKeys.v25186, maskMove100), (EN.Certificate.SharedKeys.v28272, maskMove101), (EN.Certificate.SharedKeys.v28357, maskMove102), (EN.Certificate.SharedKeys.v28272, maskMove103), (EN.Certificate.SharedKeys.v28357, maskMove104), (EN.Certificate.SharedKeys.v31318, maskMove105), (EN.Certificate.SharedKeys.v31659, maskMove106), (EN.Certificate.SharedKeys.v32038, maskMove107), (EN.Certificate.SharedKeys.v32112, maskMove108), (EN.Certificate.SharedKeys.v32189, maskMove109), (EN.Certificate.SharedKeys.v32310, maskMove110), (EN.Certificate.SharedKeys.v32189, maskMove111), (EN.Certificate.SharedKeys.v32310, maskMove112), (EN.Certificate.SharedKeys.v32402, maskMove113), (EN.Certificate.SharedKeys.v32508, maskMove114)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨760, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-3587339) 33554432, #[(⟨6, 760, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2862, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39920, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44012, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48112, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44470, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48624, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48702, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05972, maskMove82), (EN.Certificate.SharedKeys.v16738, maskMove115), (EN.Certificate.SharedKeys.v17277, maskMove84), (EN.Certificate.SharedKeys.v19380, maskMove116), (EN.Certificate.SharedKeys.v19514, maskMove86), (EN.Certificate.SharedKeys.v19380, maskMove117), (EN.Certificate.SharedKeys.v19514, maskMove88), (EN.Certificate.SharedKeys.v23199, maskMove118), (EN.Certificate.SharedKeys.v23249, maskMove90), (EN.Certificate.SharedKeys.v24146, maskMove119), (EN.Certificate.SharedKeys.v24268, maskMove92), (EN.Certificate.SharedKeys.v26497, maskMove120), (EN.Certificate.SharedKeys.v26728, maskMove94), (EN.Certificate.SharedKeys.v26497, maskMove121), (EN.Certificate.SharedKeys.v26728, maskMove96), (EN.Certificate.SharedKeys.v30865, maskMove122), (EN.Certificate.SharedKeys.v30900, maskMove98), (EN.Certificate.SharedKeys.v24558, maskMove123), (EN.Certificate.SharedKeys.v25186, maskMove100), (EN.Certificate.SharedKeys.v27545, maskMove124), (EN.Certificate.SharedKeys.v28357, maskMove102), (EN.Certificate.SharedKeys.v27545, maskMove125), (EN.Certificate.SharedKeys.v28357, maskMove104), (EN.Certificate.SharedKeys.v31627, maskMove126), (EN.Certificate.SharedKeys.v31659, maskMove106), (EN.Certificate.SharedKeys.v32070, maskMove127), (EN.Certificate.SharedKeys.v32112, maskMove108), (EN.Certificate.SharedKeys.v32244, maskMove128), (EN.Certificate.SharedKeys.v32310, maskMove110), (EN.Certificate.SharedKeys.v32244, maskMove129), (EN.Certificate.SharedKeys.v32310, maskMove112), (EN.Certificate.SharedKeys.v32450, maskMove130), (EN.Certificate.SharedKeys.v32508, maskMove114)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨760, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (465023) 33554432, #[(⟨6, 760, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6826, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39920, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05971, maskMove131), (EN.Certificate.SharedKeys.v18009, maskMove132), (EN.Certificate.SharedKeys.v18612, maskMove85), (EN.Certificate.SharedKeys.v19380, maskMove116), (EN.Certificate.SharedKeys.v19514, maskMove86), (EN.Certificate.SharedKeys.v22654, maskMove133), (EN.Certificate.SharedKeys.v22892, maskMove89), (EN.Certificate.SharedKeys.v23199, maskMove118), (EN.Certificate.SharedKeys.v23249, maskMove90), (EN.Certificate.SharedKeys.v24696, maskMove134), (EN.Certificate.SharedKeys.v25838, maskMove93), (EN.Certificate.SharedKeys.v26497, maskMove120), (EN.Certificate.SharedKeys.v26728, maskMove94), (EN.Certificate.SharedKeys.v30397, maskMove135), (EN.Certificate.SharedKeys.v30425, maskMove97), (EN.Certificate.SharedKeys.v30865, maskMove122), (EN.Certificate.SharedKeys.v30900, maskMove98), (EN.Certificate.SharedKeys.v27417, maskMove136), (EN.Certificate.SharedKeys.v28272, maskMove101), (EN.Certificate.SharedKeys.v27545, maskMove124), (EN.Certificate.SharedKeys.v28357, maskMove102), (EN.Certificate.SharedKeys.v31292, maskMove137), (EN.Certificate.SharedKeys.v31318, maskMove105), (EN.Certificate.SharedKeys.v31627, maskMove126), (EN.Certificate.SharedKeys.v31659, maskMove106), (EN.Certificate.SharedKeys.v32142, maskMove138), (EN.Certificate.SharedKeys.v32189, maskMove109), (EN.Certificate.SharedKeys.v32244, maskMove128), (EN.Certificate.SharedKeys.v32310, maskMove110), (EN.Certificate.SharedKeys.v32354, maskMove139), (EN.Certificate.SharedKeys.v32402, maskMove113), (EN.Certificate.SharedKeys.v32450, maskMove130), (EN.Certificate.SharedKeys.v32508, maskMove114)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (465023) 33554432, #[(⟨6, 760, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6826, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7152, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7156, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39664, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39920, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44008, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48048, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48700, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨760, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-198121) 67108864, #[(⟨6, 760, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39459, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41954, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42220, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43884, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44008, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44012, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48048, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48112, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48693, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48694, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48700, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05970, maskMove82), (EN.Certificate.SharedKeys.v21621, maskMove140), (EN.Certificate.SharedKeys.v22050, maskMove91), (EN.Certificate.SharedKeys.v24146, maskMove119), (EN.Certificate.SharedKeys.v24268, maskMove92), (EN.Certificate.SharedKeys.v24696, maskMove134), (EN.Certificate.SharedKeys.v25838, maskMove93), (EN.Certificate.SharedKeys.v26497, maskMove120), (EN.Certificate.SharedKeys.v26728, maskMove94), (EN.Certificate.SharedKeys.v24696, maskMove141), (EN.Certificate.SharedKeys.v25838, maskMove95), (EN.Certificate.SharedKeys.v26497, maskMove121), (EN.Certificate.SharedKeys.v26728, maskMove96), (EN.Certificate.SharedKeys.v30397, maskMove135), (EN.Certificate.SharedKeys.v30425, maskMove97), (EN.Certificate.SharedKeys.v30865, maskMove122), (EN.Certificate.SharedKeys.v30900, maskMove98), (EN.Certificate.SharedKeys.v23487, maskMove142), (EN.Certificate.SharedKeys.v32038, maskMove107), (EN.Certificate.SharedKeys.v32070, maskMove127), (EN.Certificate.SharedKeys.v32112, maskMove108), (EN.Certificate.SharedKeys.v32142, maskMove138), (EN.Certificate.SharedKeys.v32189, maskMove109), (EN.Certificate.SharedKeys.v32244, maskMove128), (EN.Certificate.SharedKeys.v32310, maskMove110), (EN.Certificate.SharedKeys.v32142, maskMove143), (EN.Certificate.SharedKeys.v32189, maskMove111), (EN.Certificate.SharedKeys.v32244, maskMove129), (EN.Certificate.SharedKeys.v32310, maskMove112), (EN.Certificate.SharedKeys.v32354, maskMove139), (EN.Certificate.SharedKeys.v32402, maskMove113), (EN.Certificate.SharedKeys.v32450, maskMove130), (EN.Certificate.SharedKeys.v32508, maskMove114)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex4 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨760, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-1375033) 33554432, #[(⟨6, 760, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39536, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42418, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44466, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44342, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44470, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48560, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48692, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48693, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48694, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48700, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48701, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48702, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05969, maskMove82), (EN.Certificate.SharedKeys.v22043, maskMove144), (EN.Certificate.SharedKeys.v25132, maskMove99), (EN.Certificate.SharedKeys.v24558, maskMove123), (EN.Certificate.SharedKeys.v25186, maskMove100), (EN.Certificate.SharedKeys.v27417, maskMove136), (EN.Certificate.SharedKeys.v28272, maskMove101), (EN.Certificate.SharedKeys.v27545, maskMove124), (EN.Certificate.SharedKeys.v28357, maskMove102), (EN.Certificate.SharedKeys.v27417, maskMove145), (EN.Certificate.SharedKeys.v28272, maskMove103), (EN.Certificate.SharedKeys.v27545, maskMove125), (EN.Certificate.SharedKeys.v28357, maskMove104), (EN.Certificate.SharedKeys.v31292, maskMove137), (EN.Certificate.SharedKeys.v31318, maskMove105), (EN.Certificate.SharedKeys.v31627, maskMove126), (EN.Certificate.SharedKeys.v31659, maskMove106), (EN.Certificate.SharedKeys.v23487, maskMove142), (EN.Certificate.SharedKeys.v32038, maskMove107), (EN.Certificate.SharedKeys.v32070, maskMove127), (EN.Certificate.SharedKeys.v32112, maskMove108), (EN.Certificate.SharedKeys.v32142, maskMove138), (EN.Certificate.SharedKeys.v32189, maskMove109), (EN.Certificate.SharedKeys.v32244, maskMove128), (EN.Certificate.SharedKeys.v32310, maskMove110), (EN.Certificate.SharedKeys.v32142, maskMove143), (EN.Certificate.SharedKeys.v32189, maskMove111), (EN.Certificate.SharedKeys.v32244, maskMove129), (EN.Certificate.SharedKeys.v32310, maskMove112), (EN.Certificate.SharedKeys.v32354, maskMove139), (EN.Certificate.SharedKeys.v32402, maskMove113), (EN.Certificate.SharedKeys.v32450, maskMove130), (EN.Certificate.SharedKeys.v32508, maskMove114)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex5 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨760, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (805257) 67108864, #[(⟨6, 760, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 760, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2552, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3064, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6904, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7156, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39672, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39537, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43884, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44012, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48049, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42418, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44470, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48561, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48689, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48693, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48695, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48701, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05979, maskMove82), (EN.Certificate.SharedKeys.v16511, maskMove83), (EN.Certificate.SharedKeys.v17279, maskMove84), (EN.Certificate.SharedKeys.v18614, maskMove85), (EN.Certificate.SharedKeys.v19515, maskMove86), (EN.Certificate.SharedKeys.v18614, maskMove87), (EN.Certificate.SharedKeys.v19515, maskMove88), (EN.Certificate.SharedKeys.v22893, maskMove89), (EN.Certificate.SharedKeys.v23250, maskMove90), (EN.Certificate.SharedKeys.v22052, maskMove91), (EN.Certificate.SharedKeys.v24270, maskMove92), (EN.Certificate.SharedKeys.v25840, maskMove93), (EN.Certificate.SharedKeys.v26729, maskMove94), (EN.Certificate.SharedKeys.v25840, maskMove95), (EN.Certificate.SharedKeys.v26729, maskMove96), (EN.Certificate.SharedKeys.v30426, maskMove97), (EN.Certificate.SharedKeys.v30901, maskMove98), (EN.Certificate.SharedKeys.v25127, maskMove99), (EN.Certificate.SharedKeys.v25183, maskMove100), (EN.Certificate.SharedKeys.v28266, maskMove101), (EN.Certificate.SharedKeys.v28353, maskMove102), (EN.Certificate.SharedKeys.v28266, maskMove103), (EN.Certificate.SharedKeys.v28353, maskMove104), (EN.Certificate.SharedKeys.v31319, maskMove105), (EN.Certificate.SharedKeys.v31660, maskMove106), (EN.Certificate.SharedKeys.v32039, maskMove107), (EN.Certificate.SharedKeys.v32113, maskMove108), (EN.Certificate.SharedKeys.v32190, maskMove109), (EN.Certificate.SharedKeys.v32311, maskMove110), (EN.Certificate.SharedKeys.v32190, maskMove111), (EN.Certificate.SharedKeys.v32311, maskMove112), (EN.Certificate.SharedKeys.v32403, maskMove113), (EN.Certificate.SharedKeys.v32509, maskMove114)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00760.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06640
end
