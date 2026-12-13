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
namespace EN.Certificate.ReplayDegreeRows.Rows06528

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
  source := 1051095
  destination := 39534
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 1051127
  destination := 41965
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 1052119
  destination := 39550
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 1052151
  destination := 41967
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 1067479
  destination := 43891
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 1067511
  destination := 44013
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 1068503
  destination := 43895
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 1068535
  destination := 44015
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 1182167
  destination := 43891
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 1182199
  destination := 44013
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 1183191
  destination := 43895
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 1183223
  destination := 44015
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 1198551
  destination := 48045
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 1198583
  destination := 48109
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 1199575
  destination := 48047
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 1199607
  destination := 48111
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1575383
  destination := 48624
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1575415
  destination := 48625
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1576407
  destination := 48625
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1576439
  destination := 48627
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1591767
  destination := 48628
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1591799
  destination := 48629
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1592791
  destination := 48629
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1592823
  destination := 48631
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1706455
  destination := 48628
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1706487
  destination := 48629
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1707479
  destination := 48629
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1707511
  destination := 48631
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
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
  level := 3
  source := 191
  destination := 191
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 4
  source := 639
  destination := 639
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 4
  source := 895
  destination := 767
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 4
  source := 2687
  destination := 767
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 4
  source := 2943
  destination := 1791
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 4
  source := 8831
  destination := 767
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 4
  source := 9087
  destination := 1791
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 4
  source := 10879
  destination := 1791
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 4
  source := 11135
  destination := 5887
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 4
  source := 17023
  destination := 5919
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 4
  source := 17279
  destination := 5951
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 4
  source := 19071
  destination := 5951
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 4
  source := 19327
  destination := 6015
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 4
  source := 25215
  destination := 5951
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 4
  source := 25471
  destination := 6015
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 4
  source := 27263
  destination := 6015
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 4
  source := 27519
  destination := 6143
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 4
  source := 8815
  destination := 759
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 4
  source := 9071
  destination := 1783
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 4
  source := 10863
  destination := 1783
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 4
  source := 11119
  destination := 5879
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 4
  source := 25199
  destination := 5950
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 25455
  destination := 6014
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 4
  source := 27247
  destination := 6014
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 4
  source := 27503
  destination := 6142
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 879
  destination := 759
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 2927
  destination := 1783
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 17263
  destination := 5950
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 19311
  destination := 6014
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 2671
  destination := 759
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 19055
  destination := 5950
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 17007
  destination := 5873
  witness := ⟨#[1, 2, 3, 4, 0, 5], #[4, 0, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 2551
  destination := 2551
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 3575
  destination := 3055
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 18935
  destination := 6895
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 19959
  destination := 7151
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 133623
  destination := 6895
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 134647
  destination := 7151
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 150007
  destination := 39663
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 151031
  destination := 39919
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 526839
  destination := 39550
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 527863
  destination := 41967
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 543223
  destination := 43895
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 544247
  destination := 44015
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 657911
  destination := 43895
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 658935
  destination := 44015
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 674295
  destination := 48047
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 675319
  destination := 48111
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 3543
  destination := 2551
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 19927
  destination := 6895
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 134615
  destination := 6895
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 150999
  destination := 39663
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 527831
  destination := 41965
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 544215
  destination := 44013
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 658903
  destination := 44013
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 675287
  destination := 48109
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 18903
  destination := 6887
  witness := ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 149975
  destination := 39655
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 543191
  destination := 43891
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 674263
  destination := 48045
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 133591
  destination := 6887
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 657879
  destination := 43891
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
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
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 3
  source := 247
  destination := 191
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 3
  source := 255
  destination := 255
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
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
  source := 511
  destination := 511
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 3
  source := 759
  destination := 255
  witness := ⟨#[2, 0, 3, 1, 4], #[1, 3, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 3
  source := 767
  destination := 511
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 3
  source := 1015
  destination := 511
  witness := ⟨#[3, 0, 1, 2, 4], #[1, 2, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 3
  source := 1023
  destination := 1023
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 3
  source := 447
  destination := 255
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 3
  source := 703
  destination := 255
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 3
  source := 959
  destination := 511
  witness := ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 3
  source := 695
  destination := 191
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 3
  source := 951
  destination := 255
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨759, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-830173) 67108864, #[(⟨6, 759, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39534, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43895, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48045, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48629, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48629, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48631, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48636, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05913, maskMove0), (EN.Certificate.SharedKeys.v21986, maskMove1), (EN.Certificate.SharedKeys.v24319, maskMove2), (EN.Certificate.SharedKeys.v22432, maskMove3), (EN.Certificate.SharedKeys.v24402, maskMove4), (EN.Certificate.SharedKeys.v26050, maskMove5), (EN.Certificate.SharedKeys.v26819, maskMove6), (EN.Certificate.SharedKeys.v26263, maskMove7), (EN.Certificate.SharedKeys.v26963, maskMove8), (EN.Certificate.SharedKeys.v26050, maskMove9), (EN.Certificate.SharedKeys.v26819, maskMove10), (EN.Certificate.SharedKeys.v26263, maskMove11), (EN.Certificate.SharedKeys.v26963, maskMove12), (EN.Certificate.SharedKeys.v30349, maskMove13), (EN.Certificate.SharedKeys.v30810, maskMove14), (EN.Certificate.SharedKeys.v30387, maskMove15), (EN.Certificate.SharedKeys.v30855, maskMove16), (EN.Certificate.SharedKeys.v31640, maskMove17), (EN.Certificate.SharedKeys.v31681, maskMove18), (EN.Certificate.SharedKeys.v31692, maskMove19), (EN.Certificate.SharedKeys.v31721, maskMove20), (EN.Certificate.SharedKeys.v31754, maskMove21), (EN.Certificate.SharedKeys.v31820, maskMove22), (EN.Certificate.SharedKeys.v31838, maskMove23), (EN.Certificate.SharedKeys.v31883, maskMove24), (EN.Certificate.SharedKeys.v31754, maskMove25), (EN.Certificate.SharedKeys.v31820, maskMove26), (EN.Certificate.SharedKeys.v31838, maskMove27), (EN.Certificate.SharedKeys.v31883, maskMove28), (EN.Certificate.SharedKeys.v31919, maskMove29), (EN.Certificate.SharedKeys.v31973, maskMove30), (EN.Certificate.SharedKeys.v31984, maskMove31), (EN.Certificate.SharedKeys.v32022, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex5 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-366469) 16777216, #[(⟨5, 191, 0, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 191, 0, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 639, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5887, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5919, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02321, maskMove33), (EN.Certificate.SharedKeys.v04655, maskMove34), (EN.Certificate.SharedKeys.v06833, maskMove35), (EN.Certificate.SharedKeys.v06878, maskMove36), (EN.Certificate.SharedKeys.v09378, maskMove37), (EN.Certificate.SharedKeys.v06880, maskMove38), (EN.Certificate.SharedKeys.v09379, maskMove39), (EN.Certificate.SharedKeys.v09417, maskMove40), (EN.Certificate.SharedKeys.v12247, maskMove41), (EN.Certificate.SharedKeys.v12452, maskMove42), (EN.Certificate.SharedKeys.v13204, maskMove43), (EN.Certificate.SharedKeys.v13248, maskMove44), (EN.Certificate.SharedKeys.v14124, maskMove45), (EN.Certificate.SharedKeys.v13250, maskMove46), (EN.Certificate.SharedKeys.v14125, maskMove47), (EN.Certificate.SharedKeys.v14180, maskMove48), (EN.Certificate.SharedKeys.v14433, maskMove49)]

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
  replayPatternAt 3 ⟨191, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-1160275) 67108864, #[(⟨5, 191, 0, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 191, 0, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 759, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5887, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5950, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6142, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02313, maskMove33), (EN.Certificate.SharedKeys.v05923, maskMove50), (EN.Certificate.SharedKeys.v06880, maskMove38), (EN.Certificate.SharedKeys.v08932, maskMove51), (EN.Certificate.SharedKeys.v09379, maskMove39), (EN.Certificate.SharedKeys.v08980, maskMove52), (EN.Certificate.SharedKeys.v09417, maskMove40), (EN.Certificate.SharedKeys.v12152, maskMove53), (EN.Certificate.SharedKeys.v12247, maskMove41), (EN.Certificate.SharedKeys.v13072, maskMove54), (EN.Certificate.SharedKeys.v13250, maskMove46), (EN.Certificate.SharedKeys.v13849, maskMove55), (EN.Certificate.SharedKeys.v14125, maskMove47), (EN.Certificate.SharedKeys.v13904, maskMove56), (EN.Certificate.SharedKeys.v14180, maskMove48), (EN.Certificate.SharedKeys.v14341, maskMove57), (EN.Certificate.SharedKeys.v14433, maskMove49)]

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
  replayPatternAt 3 ⟨191, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (18025) 67108864, #[(⟨5, 191, 0, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 191, 0, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 759, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5887, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5950, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02317, maskMove33), (EN.Certificate.SharedKeys.v05898, maskMove58), (EN.Certificate.SharedKeys.v06833, maskMove35), (EN.Certificate.SharedKeys.v08931, maskMove59), (EN.Certificate.SharedKeys.v09378, maskMove37), (EN.Certificate.SharedKeys.v08932, maskMove51), (EN.Certificate.SharedKeys.v09379, maskMove39), (EN.Certificate.SharedKeys.v12152, maskMove53), (EN.Certificate.SharedKeys.v12247, maskMove41), (EN.Certificate.SharedKeys.v13043, maskMove60), (EN.Certificate.SharedKeys.v13204, maskMove43), (EN.Certificate.SharedKeys.v13848, maskMove61), (EN.Certificate.SharedKeys.v14124, maskMove45), (EN.Certificate.SharedKeys.v13849, maskMove55), (EN.Certificate.SharedKeys.v14125, maskMove47), (EN.Certificate.SharedKeys.v14341, maskMove57), (EN.Certificate.SharedKeys.v14433, maskMove49)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-859669) 16777216, #[(⟨5, 191, 0, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 191, 0, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 759, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5887, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5950, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02314, maskMove33), (EN.Certificate.SharedKeys.v05921, maskMove62), (EN.Certificate.SharedKeys.v06878, maskMove36), (EN.Certificate.SharedKeys.v08931, maskMove59), (EN.Certificate.SharedKeys.v09378, maskMove37), (EN.Certificate.SharedKeys.v08980, maskMove52), (EN.Certificate.SharedKeys.v09417, maskMove40), (EN.Certificate.SharedKeys.v12152, maskMove53), (EN.Certificate.SharedKeys.v12247, maskMove41), (EN.Certificate.SharedKeys.v13070, maskMove63), (EN.Certificate.SharedKeys.v13248, maskMove44), (EN.Certificate.SharedKeys.v13848, maskMove61), (EN.Certificate.SharedKeys.v14124, maskMove45), (EN.Certificate.SharedKeys.v13904, maskMove56), (EN.Certificate.SharedKeys.v14180, maskMove48), (EN.Certificate.SharedKeys.v14341, maskMove57), (EN.Certificate.SharedKeys.v14433, maskMove49)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-161861) 16777216, #[(⟨5, 191, 0, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 191, 0, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 5873, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5919, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5950, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02312, maskMove33), (EN.Certificate.SharedKeys.v11955, maskMove64), (EN.Certificate.SharedKeys.v12452, maskMove42), (EN.Certificate.SharedKeys.v13043, maskMove60), (EN.Certificate.SharedKeys.v13204, maskMove43), (EN.Certificate.SharedKeys.v13070, maskMove63), (EN.Certificate.SharedKeys.v13248, maskMove44), (EN.Certificate.SharedKeys.v13848, maskMove61), (EN.Certificate.SharedKeys.v14124, maskMove45), (EN.Certificate.SharedKeys.v13072, maskMove54), (EN.Certificate.SharedKeys.v13250, maskMove46), (EN.Certificate.SharedKeys.v13849, maskMove55), (EN.Certificate.SharedKeys.v14125, maskMove47), (EN.Certificate.SharedKeys.v13904, maskMove56), (EN.Certificate.SharedKeys.v14180, maskMove48), (EN.Certificate.SharedKeys.v14341, maskMove57), (EN.Certificate.SharedKeys.v14433, maskMove49)]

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
  replayPatternAt 4 ⟨759, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (76093) 67108864, #[(⟨6, 759, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39919, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05924, maskMove0), (EN.Certificate.SharedKeys.v16493, maskMove65), (EN.Certificate.SharedKeys.v17262, maskMove66), (EN.Certificate.SharedKeys.v18570, maskMove67), (EN.Certificate.SharedKeys.v19362, maskMove68), (EN.Certificate.SharedKeys.v18578, maskMove69), (EN.Certificate.SharedKeys.v19369, maskMove70), (EN.Certificate.SharedKeys.v22623, maskMove71), (EN.Certificate.SharedKeys.v23188, maskMove72), (EN.Certificate.SharedKeys.v22407, maskMove73), (EN.Certificate.SharedKeys.v24383, maskMove74), (EN.Certificate.SharedKeys.v26230, maskMove75), (EN.Certificate.SharedKeys.v26930, maskMove76), (EN.Certificate.SharedKeys.v26247, maskMove77), (EN.Certificate.SharedKeys.v26939, maskMove78), (EN.Certificate.SharedKeys.v30377, maskMove79), (EN.Certificate.SharedKeys.v30839, maskMove80), (EN.Certificate.SharedKeys.v24314, maskMove2), (EN.Certificate.SharedKeys.v24403, maskMove4), (EN.Certificate.SharedKeys.v26820, maskMove6), (EN.Certificate.SharedKeys.v26964, maskMove8), (EN.Certificate.SharedKeys.v26825, maskMove10), (EN.Certificate.SharedKeys.v26969, maskMove12), (EN.Certificate.SharedKeys.v30811, maskMove14), (EN.Certificate.SharedKeys.v30856, maskMove16), (EN.Certificate.SharedKeys.v31682, maskMove18), (EN.Certificate.SharedKeys.v31722, maskMove20), (EN.Certificate.SharedKeys.v31821, maskMove22), (EN.Certificate.SharedKeys.v31884, maskMove24), (EN.Certificate.SharedKeys.v31827, maskMove26), (EN.Certificate.SharedKeys.v31890, maskMove28), (EN.Certificate.SharedKeys.v31974, maskMove30), (EN.Certificate.SharedKeys.v32023, maskMove32)]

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
  replayPatternAt 4 ⟨759, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-386263) 33554432, #[(⟨6, 759, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39919, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05923, maskMove0), (EN.Certificate.SharedKeys.v16505, maskMove81), (EN.Certificate.SharedKeys.v17262, maskMove66), (EN.Certificate.SharedKeys.v18599, maskMove82), (EN.Certificate.SharedKeys.v19362, maskMove68), (EN.Certificate.SharedKeys.v18603, maskMove83), (EN.Certificate.SharedKeys.v19369, maskMove70), (EN.Certificate.SharedKeys.v22643, maskMove84), (EN.Certificate.SharedKeys.v23188, maskMove72), (EN.Certificate.SharedKeys.v24302, maskMove85), (EN.Certificate.SharedKeys.v24383, maskMove74), (EN.Certificate.SharedKeys.v26786, maskMove86), (EN.Certificate.SharedKeys.v26930, maskMove76), (EN.Certificate.SharedKeys.v26795, maskMove87), (EN.Certificate.SharedKeys.v26939, maskMove78), (EN.Certificate.SharedKeys.v30787, maskMove88), (EN.Certificate.SharedKeys.v30839, maskMove80), (EN.Certificate.SharedKeys.v22426, maskMove3), (EN.Certificate.SharedKeys.v24403, maskMove4), (EN.Certificate.SharedKeys.v26262, maskMove7), (EN.Certificate.SharedKeys.v26964, maskMove8), (EN.Certificate.SharedKeys.v26268, maskMove11), (EN.Certificate.SharedKeys.v26969, maskMove12), (EN.Certificate.SharedKeys.v30388, maskMove15), (EN.Certificate.SharedKeys.v30856, maskMove16), (EN.Certificate.SharedKeys.v31693, maskMove19), (EN.Certificate.SharedKeys.v31722, maskMove20), (EN.Certificate.SharedKeys.v31839, maskMove23), (EN.Certificate.SharedKeys.v31884, maskMove24), (EN.Certificate.SharedKeys.v31842, maskMove27), (EN.Certificate.SharedKeys.v31890, maskMove28), (EN.Certificate.SharedKeys.v31985, maskMove31), (EN.Certificate.SharedKeys.v32023, maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨759, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (17459) 33554432, #[(⟨6, 759, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6887, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39919, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05922, maskMove0), (EN.Certificate.SharedKeys.v18377, maskMove89), (EN.Certificate.SharedKeys.v18570, maskMove67), (EN.Certificate.SharedKeys.v18599, maskMove82), (EN.Certificate.SharedKeys.v19362, maskMove68), (EN.Certificate.SharedKeys.v22507, maskMove90), (EN.Certificate.SharedKeys.v22623, maskMove71), (EN.Certificate.SharedKeys.v22643, maskMove84), (EN.Certificate.SharedKeys.v23188, maskMove72), (EN.Certificate.SharedKeys.v26030, maskMove91), (EN.Certificate.SharedKeys.v26230, maskMove75), (EN.Certificate.SharedKeys.v26786, maskMove86), (EN.Certificate.SharedKeys.v26930, maskMove76), (EN.Certificate.SharedKeys.v30334, maskMove92), (EN.Certificate.SharedKeys.v30377, maskMove79), (EN.Certificate.SharedKeys.v30787, maskMove88), (EN.Certificate.SharedKeys.v30839, maskMove80), (EN.Certificate.SharedKeys.v26049, maskMove5), (EN.Certificate.SharedKeys.v26820, maskMove6), (EN.Certificate.SharedKeys.v26262, maskMove7), (EN.Certificate.SharedKeys.v26964, maskMove8), (EN.Certificate.SharedKeys.v30350, maskMove13), (EN.Certificate.SharedKeys.v30811, maskMove14), (EN.Certificate.SharedKeys.v30388, maskMove15), (EN.Certificate.SharedKeys.v30856, maskMove16), (EN.Certificate.SharedKeys.v31755, maskMove21), (EN.Certificate.SharedKeys.v31821, maskMove22), (EN.Certificate.SharedKeys.v31839, maskMove23), (EN.Certificate.SharedKeys.v31884, maskMove24), (EN.Certificate.SharedKeys.v31920, maskMove29), (EN.Certificate.SharedKeys.v31974, maskMove30), (EN.Certificate.SharedKeys.v31985, maskMove31), (EN.Certificate.SharedKeys.v32023, maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex2 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨759, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-392985) 67108864, #[(⟨6, 759, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6887, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39919, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05921, maskMove0), (EN.Certificate.SharedKeys.v18381, maskMove93), (EN.Certificate.SharedKeys.v18578, maskMove69), (EN.Certificate.SharedKeys.v18603, maskMove83), (EN.Certificate.SharedKeys.v19369, maskMove70), (EN.Certificate.SharedKeys.v22507, maskMove90), (EN.Certificate.SharedKeys.v22623, maskMove71), (EN.Certificate.SharedKeys.v22643, maskMove84), (EN.Certificate.SharedKeys.v23188, maskMove72), (EN.Certificate.SharedKeys.v26038, maskMove94), (EN.Certificate.SharedKeys.v26247, maskMove77), (EN.Certificate.SharedKeys.v26795, maskMove87), (EN.Certificate.SharedKeys.v26939, maskMove78), (EN.Certificate.SharedKeys.v30334, maskMove92), (EN.Certificate.SharedKeys.v30377, maskMove79), (EN.Certificate.SharedKeys.v30787, maskMove88), (EN.Certificate.SharedKeys.v30839, maskMove80), (EN.Certificate.SharedKeys.v26053, maskMove9), (EN.Certificate.SharedKeys.v26825, maskMove10), (EN.Certificate.SharedKeys.v26268, maskMove11), (EN.Certificate.SharedKeys.v26969, maskMove12), (EN.Certificate.SharedKeys.v30350, maskMove13), (EN.Certificate.SharedKeys.v30811, maskMove14), (EN.Certificate.SharedKeys.v30388, maskMove15), (EN.Certificate.SharedKeys.v30856, maskMove16), (EN.Certificate.SharedKeys.v31761, maskMove25), (EN.Certificate.SharedKeys.v31827, maskMove26), (EN.Certificate.SharedKeys.v31842, maskMove27), (EN.Certificate.SharedKeys.v31890, maskMove28), (EN.Certificate.SharedKeys.v31920, maskMove29), (EN.Certificate.SharedKeys.v31974, maskMove30), (EN.Certificate.SharedKeys.v31985, maskMove31), (EN.Certificate.SharedKeys.v32023, maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex3 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨759, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-817487) 67108864, #[(⟨6, 759, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39534, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05920, maskMove0), (EN.Certificate.SharedKeys.v21967, maskMove95), (EN.Certificate.SharedKeys.v22407, maskMove73), (EN.Certificate.SharedKeys.v24302, maskMove85), (EN.Certificate.SharedKeys.v24383, maskMove74), (EN.Certificate.SharedKeys.v26030, maskMove91), (EN.Certificate.SharedKeys.v26230, maskMove75), (EN.Certificate.SharedKeys.v26786, maskMove86), (EN.Certificate.SharedKeys.v26930, maskMove76), (EN.Certificate.SharedKeys.v26038, maskMove94), (EN.Certificate.SharedKeys.v26247, maskMove77), (EN.Certificate.SharedKeys.v26795, maskMove87), (EN.Certificate.SharedKeys.v26939, maskMove78), (EN.Certificate.SharedKeys.v30334, maskMove92), (EN.Certificate.SharedKeys.v30377, maskMove79), (EN.Certificate.SharedKeys.v30787, maskMove88), (EN.Certificate.SharedKeys.v30839, maskMove80), (EN.Certificate.SharedKeys.v31641, maskMove17), (EN.Certificate.SharedKeys.v31682, maskMove18), (EN.Certificate.SharedKeys.v31693, maskMove19), (EN.Certificate.SharedKeys.v31722, maskMove20), (EN.Certificate.SharedKeys.v31755, maskMove21), (EN.Certificate.SharedKeys.v31821, maskMove22), (EN.Certificate.SharedKeys.v31839, maskMove23), (EN.Certificate.SharedKeys.v31884, maskMove24), (EN.Certificate.SharedKeys.v31761, maskMove25), (EN.Certificate.SharedKeys.v31827, maskMove26), (EN.Certificate.SharedKeys.v31842, maskMove27), (EN.Certificate.SharedKeys.v31890, maskMove28), (EN.Certificate.SharedKeys.v31920, maskMove29), (EN.Certificate.SharedKeys.v31974, maskMove30), (EN.Certificate.SharedKeys.v31985, maskMove31), (EN.Certificate.SharedKeys.v32023, maskMove32)]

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
  replayPatternAt 4 ⟨759, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-1287599) 67108864, #[(⟨6, 759, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39534, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05919, maskMove0), (EN.Certificate.SharedKeys.v21980, maskMove1), (EN.Certificate.SharedKeys.v24314, maskMove2), (EN.Certificate.SharedKeys.v22426, maskMove3), (EN.Certificate.SharedKeys.v24403, maskMove4), (EN.Certificate.SharedKeys.v26049, maskMove5), (EN.Certificate.SharedKeys.v26820, maskMove6), (EN.Certificate.SharedKeys.v26262, maskMove7), (EN.Certificate.SharedKeys.v26964, maskMove8), (EN.Certificate.SharedKeys.v26053, maskMove9), (EN.Certificate.SharedKeys.v26825, maskMove10), (EN.Certificate.SharedKeys.v26268, maskMove11), (EN.Certificate.SharedKeys.v26969, maskMove12), (EN.Certificate.SharedKeys.v30350, maskMove13), (EN.Certificate.SharedKeys.v30811, maskMove14), (EN.Certificate.SharedKeys.v30388, maskMove15), (EN.Certificate.SharedKeys.v30856, maskMove16), (EN.Certificate.SharedKeys.v31641, maskMove17), (EN.Certificate.SharedKeys.v31682, maskMove18), (EN.Certificate.SharedKeys.v31693, maskMove19), (EN.Certificate.SharedKeys.v31722, maskMove20), (EN.Certificate.SharedKeys.v31755, maskMove21), (EN.Certificate.SharedKeys.v31821, maskMove22), (EN.Certificate.SharedKeys.v31839, maskMove23), (EN.Certificate.SharedKeys.v31884, maskMove24), (EN.Certificate.SharedKeys.v31761, maskMove25), (EN.Certificate.SharedKeys.v31827, maskMove26), (EN.Certificate.SharedKeys.v31842, maskMove27), (EN.Certificate.SharedKeys.v31890, maskMove28), (EN.Certificate.SharedKeys.v31920, maskMove29), (EN.Certificate.SharedKeys.v31974, maskMove30), (EN.Certificate.SharedKeys.v31985, maskMove31), (EN.Certificate.SharedKeys.v32023, maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex5 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 2 ⟨63, (0, 1), (0, 2), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-17887) 2097152, #[(⟨4, 63, 0, 1, #[0, 1, 1, 0]⟩, 1), (⟨4, 63, 0, 1, #[0, 1, 2, 0]⟩, -1), (⟨5, 191, 0, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 511, 0, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 1023, 0, 1, #[0, 1, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00705, maskMove96), (EN.Certificate.SharedKeys.v02342, maskMove97), (EN.Certificate.SharedKeys.v03299, maskMove98), (EN.Certificate.SharedKeys.v03408, maskMove99), (EN.Certificate.SharedKeys.v03660, maskMove100), (EN.Certificate.SharedKeys.v03460, maskMove101), (EN.Certificate.SharedKeys.v03677, maskMove102), (EN.Certificate.SharedKeys.v03745, maskMove103), (EN.Certificate.SharedKeys.v03774, maskMove104)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex1 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-17887) 2097152, #[(⟨4, 63, 0, 1, #[0, 1, 1, 0]⟩, 1), (⟨4, 63, 0, 1, #[0, 1, 2, 0]⟩, -1), (⟨5, 191, 0, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 511, 0, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 1023, 0, 1, #[0, 1, 1, 0, 0]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  replayPatternAt 2 ⟨63, (0, 1), (0, 2), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-5945801) 67108864, #[(⟨4, 63, 0, 1, #[0, 1, 1, 0]⟩, 1), (⟨4, 63, 0, 1, #[1, 1, 1, 0]⟩, -1), (⟨5, 191, 0, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[0, 1, 1, 0, 0]⟩, -2), (⟨5, 511, 0, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 1, 0, 1, 0]⟩, -2), (⟨5, 1023, 0, 1, #[0, 1, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00712, maskMove105), (EN.Certificate.SharedKeys.v02302, maskMove33), (EN.Certificate.SharedKeys.v03299, maskMove98), (EN.Certificate.SharedKeys.v03299, maskMove106), (EN.Certificate.SharedKeys.v03660, maskMove100), (EN.Certificate.SharedKeys.v03362, maskMove107), (EN.Certificate.SharedKeys.v03677, maskMove102), (EN.Certificate.SharedKeys.v03677, maskMove108), (EN.Certificate.SharedKeys.v03774, maskMove104)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 2 ⟨63, (0, 1), (0, 2), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-1136833) 16777216, #[(⟨4, 63, 0, 1, #[0, 1, 1, 0]⟩, 1), (⟨4, 63, 0, 1, #[0, 1, 1, 1]⟩, -1), (⟨5, 191, 4, 5, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 255, 1, 7, #[1, 0, 0, 1, 0]⟩, -2), (⟨5, 511, 2, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 1, 0, 1, 0]⟩, -2), (⟨5, 1023, 0, 1, #[0, 1, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00704, maskMove105), (EN.Certificate.SharedKeys.v02410, maskMove109), (EN.Certificate.SharedKeys.v03362, maskMove107), (EN.Certificate.SharedKeys.v03460, maskMove101), (EN.Certificate.SharedKeys.v03677, maskMove102), (EN.Certificate.SharedKeys.v03460, maskMove110), (EN.Certificate.SharedKeys.v03677, maskMove108), (EN.Certificate.SharedKeys.v03745, maskMove103), (EN.Certificate.SharedKeys.v03774, maskMove104)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06528
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06544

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
  source := 2671
  destination := 759
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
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
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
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
  level := 4
  source := 639
  destination := 639
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 895
  destination := 767
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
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
  source := 9087
  destination := 1791
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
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
  source := 17279
  destination := 5951
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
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
  source := 25471
  destination := 6015
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 879
  destination := 759
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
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
  source := 17263
  destination := 5950
  witness := ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩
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
  source := 8815
  destination := 759
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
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
  source := 17007
  destination := 5873
  witness := ⟨#[1, 2, 3, 4, 0, 5], #[4, 0, 1, 2, 3, 5]⟩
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
  level := 5
  source := 18903
  destination := 6887
  witness := ⟨#[1, 2, 0, 3, 4, 5, 6], #[2, 0, 1, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 19927
  destination := 6895
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 149975
  destination := 39655
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 150999
  destination := 39663
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 543191
  destination := 43891
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 544215
  destination := 44013
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 674263
  destination := 48045
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 675287
  destination := 48109
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1067479
  destination := 43891
  witness := ⟨#[2, 0, 1, 5, 6, 3, 4], #[1, 2, 0, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1068503
  destination := 43895
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1198551
  destination := 48045
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1199575
  destination := 48047
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1591767
  destination := 48628
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1592791
  destination := 48629
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1722839
  destination := 48636
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1723863
  destination := 48637
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 133591
  destination := 6887
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 134615
  destination := 6895
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 657879
  destination := 43891
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 658903
  destination := 44013
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1182167
  destination := 43891
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 1183191
  destination := 43895
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1706455
  destination := 48628
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1707479
  destination := 48629
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 526807
  destination := 39534
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 527831
  destination := 41965
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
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
  source := 1576407
  destination := 48625
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[2, 3, 0, 1], #[2, 3, 0, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 3
  source := 247
  destination := 191
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 3
  source := 255
  destination := 255
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 3
  source := 503
  destination := 255
  witness := ⟨#[3, 1, 0, 2, 4], #[2, 1, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 3
  source := 511
  destination := 511
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 3
  source := 759
  destination := 255
  witness := ⟨#[2, 0, 3, 1, 4], #[1, 3, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 3
  source := 767
  destination := 511
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 3
  source := 1015
  destination := 511
  witness := ⟨#[3, 2, 0, 1, 4], #[2, 3, 1, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 3
  source := 1023
  destination := 1023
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
  source := 703
  destination := 255
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 3
  source := 959
  destination := 511
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-671855) 33554432, #[(⟨5, 191, 0, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 191, 0, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 759, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5887, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02333, maskMove0), (EN.Certificate.SharedKeys.v05929, maskMove1), (EN.Certificate.SharedKeys.v06887, maskMove2), (EN.Certificate.SharedKeys.v08939, maskMove3), (EN.Certificate.SharedKeys.v09385, maskMove4), (EN.Certificate.SharedKeys.v08993, maskMove5), (EN.Certificate.SharedKeys.v09430, maskMove6), (EN.Certificate.SharedKeys.v12159, maskMove7), (EN.Certificate.SharedKeys.v12253, maskMove8), (EN.Certificate.SharedKeys.v13093, maskMove9), (EN.Certificate.SharedKeys.v13271, maskMove10), (EN.Certificate.SharedKeys.v13877, maskMove11), (EN.Certificate.SharedKeys.v14153, maskMove12), (EN.Certificate.SharedKeys.v13930, maskMove13), (EN.Certificate.SharedKeys.v14206, maskMove14), (EN.Certificate.SharedKeys.v14364, maskMove15), (EN.Certificate.SharedKeys.v14456, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-890883) 67108864, #[(⟨5, 191, 0, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 191, 0, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 639, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5887, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02342, maskMove0), (EN.Certificate.SharedKeys.v04661, maskMove17), (EN.Certificate.SharedKeys.v06840, maskMove18), (EN.Certificate.SharedKeys.v06887, maskMove2), (EN.Certificate.SharedKeys.v09385, maskMove4), (EN.Certificate.SharedKeys.v06906, maskMove19), (EN.Certificate.SharedKeys.v09391, maskMove20), (EN.Certificate.SharedKeys.v09430, maskMove6), (EN.Certificate.SharedKeys.v12253, maskMove8), (EN.Certificate.SharedKeys.v12489, maskMove21), (EN.Certificate.SharedKeys.v13223, maskMove22), (EN.Certificate.SharedKeys.v13271, maskMove10), (EN.Certificate.SharedKeys.v14153, maskMove12), (EN.Certificate.SharedKeys.v13283, maskMove23), (EN.Certificate.SharedKeys.v14159, maskMove24), (EN.Certificate.SharedKeys.v14206, maskMove14), (EN.Certificate.SharedKeys.v14456, maskMove16)]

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
  replayPatternAt 3 ⟨191, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-109889) 33554432, #[(⟨5, 191, 0, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 191, 0, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 759, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5887, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02337, maskMove0), (EN.Certificate.SharedKeys.v05892, maskMove25), (EN.Certificate.SharedKeys.v06840, maskMove18), (EN.Certificate.SharedKeys.v08939, maskMove3), (EN.Certificate.SharedKeys.v09385, maskMove4), (EN.Certificate.SharedKeys.v08945, maskMove26), (EN.Certificate.SharedKeys.v09391, maskMove20), (EN.Certificate.SharedKeys.v12159, maskMove7), (EN.Certificate.SharedKeys.v12253, maskMove8), (EN.Certificate.SharedKeys.v13037, maskMove27), (EN.Certificate.SharedKeys.v13223, maskMove22), (EN.Certificate.SharedKeys.v13877, maskMove11), (EN.Certificate.SharedKeys.v14153, maskMove12), (EN.Certificate.SharedKeys.v13883, maskMove28), (EN.Certificate.SharedKeys.v14159, maskMove24), (EN.Certificate.SharedKeys.v14364, maskMove15), (EN.Certificate.SharedKeys.v14456, maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-42629) 33554432, #[(⟨5, 191, 0, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 191, 0, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 759, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5887, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02332, maskMove0), (EN.Certificate.SharedKeys.v05944, maskMove29), (EN.Certificate.SharedKeys.v06906, maskMove19), (EN.Certificate.SharedKeys.v08945, maskMove26), (EN.Certificate.SharedKeys.v09391, maskMove20), (EN.Certificate.SharedKeys.v08993, maskMove5), (EN.Certificate.SharedKeys.v09430, maskMove6), (EN.Certificate.SharedKeys.v12159, maskMove7), (EN.Certificate.SharedKeys.v12253, maskMove8), (EN.Certificate.SharedKeys.v13100, maskMove30), (EN.Certificate.SharedKeys.v13283, maskMove23), (EN.Certificate.SharedKeys.v13883, maskMove28), (EN.Certificate.SharedKeys.v14159, maskMove24), (EN.Certificate.SharedKeys.v13930, maskMove13), (EN.Certificate.SharedKeys.v14206, maskMove14), (EN.Certificate.SharedKeys.v14364, maskMove15), (EN.Certificate.SharedKeys.v14456, maskMove16)]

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
  replayPatternAt 3 ⟨191, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-76463) 33554432, #[(⟨5, 191, 0, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 191, 0, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 5873, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02331, maskMove0), (EN.Certificate.SharedKeys.v11997, maskMove31), (EN.Certificate.SharedKeys.v12489, maskMove21), (EN.Certificate.SharedKeys.v13037, maskMove27), (EN.Certificate.SharedKeys.v13223, maskMove22), (EN.Certificate.SharedKeys.v13093, maskMove9), (EN.Certificate.SharedKeys.v13271, maskMove10), (EN.Certificate.SharedKeys.v13877, maskMove11), (EN.Certificate.SharedKeys.v14153, maskMove12), (EN.Certificate.SharedKeys.v13100, maskMove30), (EN.Certificate.SharedKeys.v13283, maskMove23), (EN.Certificate.SharedKeys.v13883, maskMove28), (EN.Certificate.SharedKeys.v14159, maskMove24), (EN.Certificate.SharedKeys.v13930, maskMove13), (EN.Certificate.SharedKeys.v14206, maskMove14), (EN.Certificate.SharedKeys.v14364, maskMove15), (EN.Certificate.SharedKeys.v14456, maskMove16)]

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
  replayPatternAt 4 ⟨759, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (27333) 67108864, #[(⟨6, 759, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39919, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43895, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43895, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48047, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 41965, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05929, maskMove32), (EN.Certificate.SharedKeys.v16494, maskMove33), (EN.Certificate.SharedKeys.v17263, maskMove34), (EN.Certificate.SharedKeys.v18571, maskMove35), (EN.Certificate.SharedKeys.v19363, maskMove36), (EN.Certificate.SharedKeys.v18580, maskMove37), (EN.Certificate.SharedKeys.v19370, maskMove38), (EN.Certificate.SharedKeys.v22624, maskMove39), (EN.Certificate.SharedKeys.v23189, maskMove40), (EN.Certificate.SharedKeys.v22410, maskMove41), (EN.Certificate.SharedKeys.v24385, maskMove42), (EN.Certificate.SharedKeys.v26231, maskMove43), (EN.Certificate.SharedKeys.v26932, maskMove44), (EN.Certificate.SharedKeys.v26250, maskMove45), (EN.Certificate.SharedKeys.v26942, maskMove46), (EN.Certificate.SharedKeys.v30378, maskMove47), (EN.Certificate.SharedKeys.v30841, maskMove48), (EN.Certificate.SharedKeys.v24304, maskMove49), (EN.Certificate.SharedKeys.v24385, maskMove50), (EN.Certificate.SharedKeys.v26788, maskMove51), (EN.Certificate.SharedKeys.v26932, maskMove52), (EN.Certificate.SharedKeys.v26798, maskMove53), (EN.Certificate.SharedKeys.v26942, maskMove54), (EN.Certificate.SharedKeys.v30789, maskMove55), (EN.Certificate.SharedKeys.v30841, maskMove56), (EN.Certificate.SharedKeys.v31683, maskMove57), (EN.Certificate.SharedKeys.v31723, maskMove58), (EN.Certificate.SharedKeys.v31822, maskMove59), (EN.Certificate.SharedKeys.v31885, maskMove60), (EN.Certificate.SharedKeys.v31829, maskMove61), (EN.Certificate.SharedKeys.v31891, maskMove62), (EN.Certificate.SharedKeys.v31975, maskMove63), (EN.Certificate.SharedKeys.v32024, maskMove64)]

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
  replayPatternAt 4 ⟨759, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (27333) 67108864, #[(⟨6, 759, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39919, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48109, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39550, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05929, maskMove32), (EN.Certificate.SharedKeys.v16494, maskMove33), (EN.Certificate.SharedKeys.v17263, maskMove34), (EN.Certificate.SharedKeys.v18571, maskMove35), (EN.Certificate.SharedKeys.v19363, maskMove36), (EN.Certificate.SharedKeys.v18580, maskMove37), (EN.Certificate.SharedKeys.v19370, maskMove38), (EN.Certificate.SharedKeys.v22624, maskMove39), (EN.Certificate.SharedKeys.v23189, maskMove40), (EN.Certificate.SharedKeys.v22410, maskMove41), (EN.Certificate.SharedKeys.v24385, maskMove42), (EN.Certificate.SharedKeys.v26231, maskMove43), (EN.Certificate.SharedKeys.v26932, maskMove44), (EN.Certificate.SharedKeys.v26250, maskMove45), (EN.Certificate.SharedKeys.v26942, maskMove46), (EN.Certificate.SharedKeys.v30378, maskMove47), (EN.Certificate.SharedKeys.v30841, maskMove48), (EN.Certificate.SharedKeys.v24304, maskMove49), (EN.Certificate.SharedKeys.v24385, maskMove50), (EN.Certificate.SharedKeys.v26788, maskMove51), (EN.Certificate.SharedKeys.v26932, maskMove52), (EN.Certificate.SharedKeys.v26798, maskMove53), (EN.Certificate.SharedKeys.v26942, maskMove54), (EN.Certificate.SharedKeys.v30789, maskMove55), (EN.Certificate.SharedKeys.v30841, maskMove56), (EN.Certificate.SharedKeys.v31683, maskMove57), (EN.Certificate.SharedKeys.v31723, maskMove58), (EN.Certificate.SharedKeys.v31822, maskMove59), (EN.Certificate.SharedKeys.v31885, maskMove60), (EN.Certificate.SharedKeys.v31829, maskMove61), (EN.Certificate.SharedKeys.v31891, maskMove62), (EN.Certificate.SharedKeys.v31975, maskMove63), (EN.Certificate.SharedKeys.v32024, maskMove64)]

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
  replayPatternAt 4 ⟨759, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (116919) 33554432, #[(⟨6, 759, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6887, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7151, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39919, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43895, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48045, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48047, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48109, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48111, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48628, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48631, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48639, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05928, maskMove32), (EN.Certificate.SharedKeys.v18375, maskMove65), (EN.Certificate.SharedKeys.v18571, maskMove35), (EN.Certificate.SharedKeys.v18571, maskMove66), (EN.Certificate.SharedKeys.v19363, maskMove36), (EN.Certificate.SharedKeys.v22508, maskMove67), (EN.Certificate.SharedKeys.v22624, maskMove39), (EN.Certificate.SharedKeys.v22624, maskMove68), (EN.Certificate.SharedKeys.v23189, maskMove40), (EN.Certificate.SharedKeys.v26031, maskMove69), (EN.Certificate.SharedKeys.v26231, maskMove43), (EN.Certificate.SharedKeys.v26788, maskMove70), (EN.Certificate.SharedKeys.v26932, maskMove44), (EN.Certificate.SharedKeys.v30335, maskMove71), (EN.Certificate.SharedKeys.v30378, maskMove47), (EN.Certificate.SharedKeys.v30789, maskMove72), (EN.Certificate.SharedKeys.v30841, maskMove48), (EN.Certificate.SharedKeys.v26031, maskMove73), (EN.Certificate.SharedKeys.v26788, maskMove51), (EN.Certificate.SharedKeys.v26231, maskMove74), (EN.Certificate.SharedKeys.v26932, maskMove52), (EN.Certificate.SharedKeys.v30335, maskMove75), (EN.Certificate.SharedKeys.v30789, maskMove55), (EN.Certificate.SharedKeys.v30378, maskMove76), (EN.Certificate.SharedKeys.v30841, maskMove56), (EN.Certificate.SharedKeys.v31756, maskMove77), (EN.Certificate.SharedKeys.v31822, maskMove59), (EN.Certificate.SharedKeys.v31822, maskMove78), (EN.Certificate.SharedKeys.v31885, maskMove60), (EN.Certificate.SharedKeys.v31921, maskMove79), (EN.Certificate.SharedKeys.v31975, maskMove63), (EN.Certificate.SharedKeys.v31975, maskMove80), (EN.Certificate.SharedKeys.v32024, maskMove64)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex2 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨759, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (57201) 33554432, #[(⟨6, 759, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6887, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7151, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39919, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43895, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44015, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48045, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48047, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48109, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48111, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48628, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48631, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48639, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05927, maskMove32), (EN.Certificate.SharedKeys.v18382, maskMove81), (EN.Certificate.SharedKeys.v18580, maskMove37), (EN.Certificate.SharedKeys.v18580, maskMove82), (EN.Certificate.SharedKeys.v19370, maskMove38), (EN.Certificate.SharedKeys.v22508, maskMove67), (EN.Certificate.SharedKeys.v22624, maskMove39), (EN.Certificate.SharedKeys.v22624, maskMove68), (EN.Certificate.SharedKeys.v23189, maskMove40), (EN.Certificate.SharedKeys.v26041, maskMove83), (EN.Certificate.SharedKeys.v26250, maskMove45), (EN.Certificate.SharedKeys.v26798, maskMove84), (EN.Certificate.SharedKeys.v26942, maskMove46), (EN.Certificate.SharedKeys.v30335, maskMove71), (EN.Certificate.SharedKeys.v30378, maskMove47), (EN.Certificate.SharedKeys.v30789, maskMove72), (EN.Certificate.SharedKeys.v30841, maskMove48), (EN.Certificate.SharedKeys.v26041, maskMove85), (EN.Certificate.SharedKeys.v26798, maskMove53), (EN.Certificate.SharedKeys.v26250, maskMove86), (EN.Certificate.SharedKeys.v26942, maskMove54), (EN.Certificate.SharedKeys.v30335, maskMove75), (EN.Certificate.SharedKeys.v30789, maskMove55), (EN.Certificate.SharedKeys.v30378, maskMove76), (EN.Certificate.SharedKeys.v30841, maskMove56), (EN.Certificate.SharedKeys.v31762, maskMove87), (EN.Certificate.SharedKeys.v31829, maskMove61), (EN.Certificate.SharedKeys.v31829, maskMove88), (EN.Certificate.SharedKeys.v31891, maskMove62), (EN.Certificate.SharedKeys.v31921, maskMove79), (EN.Certificate.SharedKeys.v31975, maskMove63), (EN.Certificate.SharedKeys.v31975, maskMove80), (EN.Certificate.SharedKeys.v32024, maskMove64)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex3 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨759, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (338093) 67108864, #[(⟨6, 759, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39534, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48627, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48631, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48631, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48639, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05926, maskMove32), (EN.Certificate.SharedKeys.v21970, maskMove89), (EN.Certificate.SharedKeys.v22410, maskMove41), (EN.Certificate.SharedKeys.v24304, maskMove90), (EN.Certificate.SharedKeys.v24385, maskMove42), (EN.Certificate.SharedKeys.v26031, maskMove69), (EN.Certificate.SharedKeys.v26231, maskMove43), (EN.Certificate.SharedKeys.v26788, maskMove70), (EN.Certificate.SharedKeys.v26932, maskMove44), (EN.Certificate.SharedKeys.v26041, maskMove83), (EN.Certificate.SharedKeys.v26250, maskMove45), (EN.Certificate.SharedKeys.v26798, maskMove84), (EN.Certificate.SharedKeys.v26942, maskMove46), (EN.Certificate.SharedKeys.v30335, maskMove71), (EN.Certificate.SharedKeys.v30378, maskMove47), (EN.Certificate.SharedKeys.v30789, maskMove72), (EN.Certificate.SharedKeys.v30841, maskMove48), (EN.Certificate.SharedKeys.v31642, maskMove91), (EN.Certificate.SharedKeys.v31683, maskMove57), (EN.Certificate.SharedKeys.v31683, maskMove92), (EN.Certificate.SharedKeys.v31723, maskMove58), (EN.Certificate.SharedKeys.v31756, maskMove77), (EN.Certificate.SharedKeys.v31822, maskMove59), (EN.Certificate.SharedKeys.v31822, maskMove78), (EN.Certificate.SharedKeys.v31885, maskMove60), (EN.Certificate.SharedKeys.v31762, maskMove87), (EN.Certificate.SharedKeys.v31829, maskMove61), (EN.Certificate.SharedKeys.v31829, maskMove88), (EN.Certificate.SharedKeys.v31891, maskMove62), (EN.Certificate.SharedKeys.v31921, maskMove79), (EN.Certificate.SharedKeys.v31975, maskMove63), (EN.Certificate.SharedKeys.v31975, maskMove80), (EN.Certificate.SharedKeys.v32024, maskMove64)]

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
  replayPatternAt 4 ⟨759, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (338093) 67108864, #[(⟨6, 759, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39534, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48627, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48631, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48631, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48639, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05926, maskMove32), (EN.Certificate.SharedKeys.v21970, maskMove89), (EN.Certificate.SharedKeys.v22410, maskMove41), (EN.Certificate.SharedKeys.v24304, maskMove90), (EN.Certificate.SharedKeys.v24385, maskMove42), (EN.Certificate.SharedKeys.v26031, maskMove69), (EN.Certificate.SharedKeys.v26231, maskMove43), (EN.Certificate.SharedKeys.v26788, maskMove70), (EN.Certificate.SharedKeys.v26932, maskMove44), (EN.Certificate.SharedKeys.v26041, maskMove83), (EN.Certificate.SharedKeys.v26250, maskMove45), (EN.Certificate.SharedKeys.v26798, maskMove84), (EN.Certificate.SharedKeys.v26942, maskMove46), (EN.Certificate.SharedKeys.v30335, maskMove71), (EN.Certificate.SharedKeys.v30378, maskMove47), (EN.Certificate.SharedKeys.v30789, maskMove72), (EN.Certificate.SharedKeys.v30841, maskMove48), (EN.Certificate.SharedKeys.v31642, maskMove91), (EN.Certificate.SharedKeys.v31683, maskMove57), (EN.Certificate.SharedKeys.v31683, maskMove92), (EN.Certificate.SharedKeys.v31723, maskMove58), (EN.Certificate.SharedKeys.v31756, maskMove77), (EN.Certificate.SharedKeys.v31822, maskMove59), (EN.Certificate.SharedKeys.v31822, maskMove78), (EN.Certificate.SharedKeys.v31885, maskMove60), (EN.Certificate.SharedKeys.v31762, maskMove87), (EN.Certificate.SharedKeys.v31829, maskMove61), (EN.Certificate.SharedKeys.v31829, maskMove88), (EN.Certificate.SharedKeys.v31891, maskMove62), (EN.Certificate.SharedKeys.v31921, maskMove79), (EN.Certificate.SharedKeys.v31975, maskMove63), (EN.Certificate.SharedKeys.v31975, maskMove80), (EN.Certificate.SharedKeys.v32024, maskMove64)]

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
  replayPatternAt 2 ⟨63, (0, 1), (2, 3), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-472515) 67108864, #[(⟨4, 63, 0, 5, #[0, 1, 0, 1]⟩, 1), (⟨4, 63, 0, 5, #[0, 1, 0, 2]⟩, -1), (⟨5, 191, 0, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 511, 0, 7, #[0, 1, 1, 0, 0]⟩, -2), (⟨5, 255, 1, 5, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 511, 0, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 1023, 0, 7, #[0, 1, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00724, maskMove93), (EN.Certificate.SharedKeys.v02358, maskMove94), (EN.Certificate.SharedKeys.v03332, maskMove95), (EN.Certificate.SharedKeys.v03419, maskMove96), (EN.Certificate.SharedKeys.v03698, maskMove97), (EN.Certificate.SharedKeys.v03421, maskMove98), (EN.Certificate.SharedKeys.v03699, maskMove99), (EN.Certificate.SharedKeys.v03699, maskMove100), (EN.Certificate.SharedKeys.v03786, maskMove101)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex1 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 2 ⟨63, (0, 1), (2, 3), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-472515) 67108864, #[(⟨4, 63, 0, 5, #[0, 1, 0, 1]⟩, 1), (⟨4, 63, 0, 5, #[0, 1, 0, 2]⟩, -1), (⟨5, 191, 0, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 5, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 511, 0, 7, #[0, 1, 1, 0, 0]⟩, -2), (⟨5, 255, 0, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 511, 0, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 1023, 0, 7, #[0, 1, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00724, maskMove93), (EN.Certificate.SharedKeys.v02358, maskMove94), (EN.Certificate.SharedKeys.v03332, maskMove95), (EN.Certificate.SharedKeys.v03419, maskMove96), (EN.Certificate.SharedKeys.v03698, maskMove97), (EN.Certificate.SharedKeys.v03421, maskMove98), (EN.Certificate.SharedKeys.v03699, maskMove99), (EN.Certificate.SharedKeys.v03699, maskMove100), (EN.Certificate.SharedKeys.v03786, maskMove101)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex1 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 2 ⟨63, (0, 1), (2, 3), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-1378759) 67108864, #[(⟨4, 63, 0, 5, #[0, 1, 0, 1]⟩, 1), (⟨4, 63, 0, 5, #[0, 1, 1, 1]⟩, -1), (⟨5, 191, 0, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 255, 0, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 5, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 511, 0, 7, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 5, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 511, 0, 7, #[0, 1, 0, 1, 0]⟩, -2), (⟨5, 1023, 0, 7, #[0, 1, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00725, maskMove93), (EN.Certificate.SharedKeys.v02354, maskMove0), (EN.Certificate.SharedKeys.v03332, maskMove95), (EN.Certificate.SharedKeys.v03415, maskMove102), (EN.Certificate.SharedKeys.v03698, maskMove97), (EN.Certificate.SharedKeys.v03419, maskMove103), (EN.Certificate.SharedKeys.v03699, maskMove99), (EN.Certificate.SharedKeys.v03698, maskMove104), (EN.Certificate.SharedKeys.v03786, maskMove101)]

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
  replayPatternAt 2 ⟨63, (0, 1), (2, 3), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-1378759) 67108864, #[(⟨4, 63, 0, 5, #[0, 1, 0, 1]⟩, 1), (⟨4, 63, 0, 5, #[0, 1, 1, 1]⟩, -1), (⟨5, 191, 0, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 5, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 255, 0, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 511, 0, 7, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 5, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 511, 0, 7, #[0, 1, 0, 1, 0]⟩, -2), (⟨5, 1023, 0, 7, #[0, 1, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00725, maskMove93), (EN.Certificate.SharedKeys.v02354, maskMove0), (EN.Certificate.SharedKeys.v03332, maskMove95), (EN.Certificate.SharedKeys.v03415, maskMove102), (EN.Certificate.SharedKeys.v03698, maskMove97), (EN.Certificate.SharedKeys.v03419, maskMove103), (EN.Certificate.SharedKeys.v03699, maskMove99), (EN.Certificate.SharedKeys.v03698, maskMove104), (EN.Certificate.SharedKeys.v03786, maskMove101)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-442381) 67108864, #[(⟨5, 191, 0, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 191, 0, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 759, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5887, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6142, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02350, maskMove0), (EN.Certificate.SharedKeys.v05933, maskMove29), (EN.Certificate.SharedKeys.v06894, maskMove19), (EN.Certificate.SharedKeys.v08960, maskMove26), (EN.Certificate.SharedKeys.v09399, maskMove20), (EN.Certificate.SharedKeys.v08986, maskMove5), (EN.Certificate.SharedKeys.v09423, maskMove6), (EN.Certificate.SharedKeys.v12171, maskMove7), (EN.Certificate.SharedKeys.v12259, maskMove8), (EN.Certificate.SharedKeys.v13097, maskMove30), (EN.Certificate.SharedKeys.v13278, maskMove23), (EN.Certificate.SharedKeys.v13891, maskMove28), (EN.Certificate.SharedKeys.v14167, maskMove24), (EN.Certificate.SharedKeys.v13923, maskMove13), (EN.Certificate.SharedKeys.v14199, maskMove14), (EN.Certificate.SharedKeys.v14370, maskMove15), (EN.Certificate.SharedKeys.v14462, maskMove16)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06544
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06560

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
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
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
  source := 879
  destination := 759
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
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
  source := 17263
  destination := 5950
  witness := ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩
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
  source := 25199
  destination := 5950
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 4
  source := 759
  destination := 759
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 2551
  destination := 2551
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 3575
  destination := 3055
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 18935
  destination := 6895
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 19959
  destination := 7151
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 133623
  destination := 6895
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 134647
  destination := 7151
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 150007
  destination := 39663
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 151031
  destination := 39919
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 526839
  destination := 39550
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 527863
  destination := 41967
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 543223
  destination := 43895
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 544247
  destination := 44015
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 657911
  destination := 43895
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 658935
  destination := 44015
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 674295
  destination := 48047
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 675319
  destination := 48111
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1051127
  destination := 41965
  witness := ⟨#[1, 0, 4, 3, 6, 2, 5], #[1, 0, 5, 3, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1052151
  destination := 41967
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1067511
  destination := 44013
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1068535
  destination := 44015
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1182199
  destination := 44013
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1183223
  destination := 44015
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1198583
  destination := 48109
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1199607
  destination := 48111
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1575415
  destination := 48625
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1576439
  destination := 48627
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1591799
  destination := 48629
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1592823
  destination := 48631
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1706487
  destination := 48629
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1707511
  destination := 48631
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1722871
  destination := 48637
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1723895
  destination := 48639
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 18903
  destination := 6887
  witness := ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 19927
  destination := 6895
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 149975
  destination := 39655
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 150999
  destination := 39663
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 543191
  destination := 43891
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 544215
  destination := 44013
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 674263
  destination := 48045
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 675287
  destination := 48109
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1067479
  destination := 43891
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1068503
  destination := 43895
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1198551
  destination := 48045
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1199575
  destination := 48047
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1591767
  destination := 48628
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1592791
  destination := 48629
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1722839
  destination := 48636
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1723863
  destination := 48637
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 526807
  destination := 39534
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 527831
  destination := 41965
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 657879
  destination := 43891
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 658903
  destination := 44013
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 1575383
  destination := 48624
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1576407
  destination := 48625
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 1706455
  destination := 48628
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1707479
  destination := 48629
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 2671
  destination := 759
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 19055
  destination := 5950
  witness := ⟨#[2, 3, 0, 4, 1, 5], #[2, 4, 0, 1, 3, 5]⟩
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
  source := 8815
  destination := 759
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 759
  destination := 759
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 134647
  destination := 7151
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 1051127
  destination := 41965
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 1052151
  destination := 41967
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 1198583
  destination := 48109
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 1199607
  destination := 48111
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 1707511
  destination := 48631
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-462591) 33554432, #[(⟨5, 191, 0, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 191, 0, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 639, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5887, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5919, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 1, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02358, maskMove0), (EN.Certificate.SharedKeys.v04666, maskMove1), (EN.Certificate.SharedKeys.v06852, maskMove2), (EN.Certificate.SharedKeys.v06892, maskMove3), (EN.Certificate.SharedKeys.v09398, maskMove4), (EN.Certificate.SharedKeys.v06894, maskMove5), (EN.Certificate.SharedKeys.v09399, maskMove6), (EN.Certificate.SharedKeys.v09423, maskMove7), (EN.Certificate.SharedKeys.v12259, maskMove8), (EN.Certificate.SharedKeys.v12494, maskMove9), (EN.Certificate.SharedKeys.v13229, maskMove10), (EN.Certificate.SharedKeys.v13276, maskMove11), (EN.Certificate.SharedKeys.v14166, maskMove12), (EN.Certificate.SharedKeys.v13278, maskMove13), (EN.Certificate.SharedKeys.v14167, maskMove14), (EN.Certificate.SharedKeys.v14199, maskMove15), (EN.Certificate.SharedKeys.v14462, maskMove16)]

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
  replayPatternAt 3 ⟨191, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-161837) 16777216, #[(⟨5, 191, 0, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 191, 0, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 759, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5887, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02351, maskMove0), (EN.Certificate.SharedKeys.v05932, maskMove17), (EN.Certificate.SharedKeys.v06892, maskMove3), (EN.Certificate.SharedKeys.v08959, maskMove18), (EN.Certificate.SharedKeys.v09398, maskMove4), (EN.Certificate.SharedKeys.v08986, maskMove19), (EN.Certificate.SharedKeys.v09423, maskMove7), (EN.Certificate.SharedKeys.v12171, maskMove20), (EN.Certificate.SharedKeys.v12259, maskMove8), (EN.Certificate.SharedKeys.v13096, maskMove21), (EN.Certificate.SharedKeys.v13276, maskMove11), (EN.Certificate.SharedKeys.v13890, maskMove22), (EN.Certificate.SharedKeys.v14166, maskMove12), (EN.Certificate.SharedKeys.v13923, maskMove23), (EN.Certificate.SharedKeys.v14199, maskMove15), (EN.Certificate.SharedKeys.v14370, maskMove24), (EN.Certificate.SharedKeys.v14462, maskMove16)]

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
  replayPatternAt 3 ⟨191, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-602257) 67108864, #[(⟨5, 191, 0, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 191, 0, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 759, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5887, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 1, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 1, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02354, maskMove0), (EN.Certificate.SharedKeys.v05903, maskMove25), (EN.Certificate.SharedKeys.v06852, maskMove2), (EN.Certificate.SharedKeys.v08959, maskMove18), (EN.Certificate.SharedKeys.v09398, maskMove4), (EN.Certificate.SharedKeys.v08960, maskMove26), (EN.Certificate.SharedKeys.v09399, maskMove6), (EN.Certificate.SharedKeys.v12171, maskMove20), (EN.Certificate.SharedKeys.v12259, maskMove8), (EN.Certificate.SharedKeys.v13053, maskMove27), (EN.Certificate.SharedKeys.v13229, maskMove10), (EN.Certificate.SharedKeys.v13890, maskMove22), (EN.Certificate.SharedKeys.v14166, maskMove12), (EN.Certificate.SharedKeys.v13891, maskMove28), (EN.Certificate.SharedKeys.v14167, maskMove14), (EN.Certificate.SharedKeys.v14370, maskMove24), (EN.Certificate.SharedKeys.v14462, maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-676775) 67108864, #[(⟨5, 191, 0, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 191, 0, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 5873, 5, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5950, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 1, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 1, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02349, maskMove0), (EN.Certificate.SharedKeys.v12003, maskMove29), (EN.Certificate.SharedKeys.v12494, maskMove9), (EN.Certificate.SharedKeys.v13053, maskMove27), (EN.Certificate.SharedKeys.v13229, maskMove10), (EN.Certificate.SharedKeys.v13096, maskMove21), (EN.Certificate.SharedKeys.v13276, maskMove11), (EN.Certificate.SharedKeys.v13890, maskMove22), (EN.Certificate.SharedKeys.v14166, maskMove12), (EN.Certificate.SharedKeys.v13097, maskMove30), (EN.Certificate.SharedKeys.v13278, maskMove13), (EN.Certificate.SharedKeys.v13891, maskMove28), (EN.Certificate.SharedKeys.v14167, maskMove14), (EN.Certificate.SharedKeys.v13923, maskMove23), (EN.Certificate.SharedKeys.v14199, maskMove15), (EN.Certificate.SharedKeys.v14370, maskMove24), (EN.Certificate.SharedKeys.v14462, maskMove16)]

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
  replayPatternAt 4 ⟨759, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (65739) 16777216, #[(⟨6, 759, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6895, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39919, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43895, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43895, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48047, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 41965, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48629, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05933, maskMove31), (EN.Certificate.SharedKeys.v16495, maskMove32), (EN.Certificate.SharedKeys.v17264, maskMove33), (EN.Certificate.SharedKeys.v18572, maskMove34), (EN.Certificate.SharedKeys.v19364, maskMove35), (EN.Certificate.SharedKeys.v18579, maskMove36), (EN.Certificate.SharedKeys.v19364, maskMove37), (EN.Certificate.SharedKeys.v22625, maskMove38), (EN.Certificate.SharedKeys.v23190, maskMove39), (EN.Certificate.SharedKeys.v22411, maskMove40), (EN.Certificate.SharedKeys.v24386, maskMove41), (EN.Certificate.SharedKeys.v26233, maskMove42), (EN.Certificate.SharedKeys.v26933, maskMove43), (EN.Certificate.SharedKeys.v26248, maskMove44), (EN.Certificate.SharedKeys.v26941, maskMove45), (EN.Certificate.SharedKeys.v30379, maskMove46), (EN.Certificate.SharedKeys.v30842, maskMove47), (EN.Certificate.SharedKeys.v24305, maskMove48), (EN.Certificate.SharedKeys.v24386, maskMove49), (EN.Certificate.SharedKeys.v26797, maskMove50), (EN.Certificate.SharedKeys.v26941, maskMove51), (EN.Certificate.SharedKeys.v26789, maskMove52), (EN.Certificate.SharedKeys.v26933, maskMove53), (EN.Certificate.SharedKeys.v30790, maskMove54), (EN.Certificate.SharedKeys.v30842, maskMove55), (EN.Certificate.SharedKeys.v31684, maskMove56), (EN.Certificate.SharedKeys.v31724, maskMove57), (EN.Certificate.SharedKeys.v31823, maskMove58), (EN.Certificate.SharedKeys.v31886, maskMove59), (EN.Certificate.SharedKeys.v31828, maskMove60), (EN.Certificate.SharedKeys.v31886, maskMove61), (EN.Certificate.SharedKeys.v31976, maskMove62), (EN.Certificate.SharedKeys.v32025, maskMove63)]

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
  replayPatternAt 4 ⟨759, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (65739) 16777216, #[(⟨6, 759, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6895, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39919, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48109, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39550, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48629, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05933, maskMove31), (EN.Certificate.SharedKeys.v16495, maskMove32), (EN.Certificate.SharedKeys.v17264, maskMove33), (EN.Certificate.SharedKeys.v18572, maskMove34), (EN.Certificate.SharedKeys.v19364, maskMove35), (EN.Certificate.SharedKeys.v18579, maskMove36), (EN.Certificate.SharedKeys.v19364, maskMove37), (EN.Certificate.SharedKeys.v22625, maskMove38), (EN.Certificate.SharedKeys.v23190, maskMove39), (EN.Certificate.SharedKeys.v22411, maskMove40), (EN.Certificate.SharedKeys.v24386, maskMove41), (EN.Certificate.SharedKeys.v26233, maskMove42), (EN.Certificate.SharedKeys.v26933, maskMove43), (EN.Certificate.SharedKeys.v26248, maskMove44), (EN.Certificate.SharedKeys.v26941, maskMove45), (EN.Certificate.SharedKeys.v30379, maskMove46), (EN.Certificate.SharedKeys.v30842, maskMove47), (EN.Certificate.SharedKeys.v24305, maskMove48), (EN.Certificate.SharedKeys.v24386, maskMove49), (EN.Certificate.SharedKeys.v26797, maskMove50), (EN.Certificate.SharedKeys.v26941, maskMove51), (EN.Certificate.SharedKeys.v26789, maskMove52), (EN.Certificate.SharedKeys.v26933, maskMove53), (EN.Certificate.SharedKeys.v30790, maskMove54), (EN.Certificate.SharedKeys.v30842, maskMove55), (EN.Certificate.SharedKeys.v31684, maskMove56), (EN.Certificate.SharedKeys.v31724, maskMove57), (EN.Certificate.SharedKeys.v31823, maskMove58), (EN.Certificate.SharedKeys.v31886, maskMove59), (EN.Certificate.SharedKeys.v31828, maskMove60), (EN.Certificate.SharedKeys.v31886, maskMove61), (EN.Certificate.SharedKeys.v31976, maskMove62), (EN.Certificate.SharedKeys.v32025, maskMove63)]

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
  replayPatternAt 4 ⟨759, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-183531) 67108864, #[(⟨6, 759, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6887, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39919, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48047, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48109, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48111, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43891, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48639, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05932, maskMove31), (EN.Certificate.SharedKeys.v18378, maskMove64), (EN.Certificate.SharedKeys.v18572, maskMove34), (EN.Certificate.SharedKeys.v18579, maskMove65), (EN.Certificate.SharedKeys.v19364, maskMove35), (EN.Certificate.SharedKeys.v22509, maskMove66), (EN.Certificate.SharedKeys.v22625, maskMove38), (EN.Certificate.SharedKeys.v22625, maskMove67), (EN.Certificate.SharedKeys.v23190, maskMove39), (EN.Certificate.SharedKeys.v26035, maskMove68), (EN.Certificate.SharedKeys.v26233, maskMove42), (EN.Certificate.SharedKeys.v26789, maskMove69), (EN.Certificate.SharedKeys.v26933, maskMove43), (EN.Certificate.SharedKeys.v30336, maskMove70), (EN.Certificate.SharedKeys.v30379, maskMove46), (EN.Certificate.SharedKeys.v30790, maskMove71), (EN.Certificate.SharedKeys.v30842, maskMove47), (EN.Certificate.SharedKeys.v26039, maskMove72), (EN.Certificate.SharedKeys.v26797, maskMove50), (EN.Certificate.SharedKeys.v26248, maskMove73), (EN.Certificate.SharedKeys.v26941, maskMove51), (EN.Certificate.SharedKeys.v30336, maskMove74), (EN.Certificate.SharedKeys.v30790, maskMove54), (EN.Certificate.SharedKeys.v30379, maskMove75), (EN.Certificate.SharedKeys.v30842, maskMove55), (EN.Certificate.SharedKeys.v31757, maskMove76), (EN.Certificate.SharedKeys.v31823, maskMove58), (EN.Certificate.SharedKeys.v31828, maskMove77), (EN.Certificate.SharedKeys.v31886, maskMove59), (EN.Certificate.SharedKeys.v31922, maskMove78), (EN.Certificate.SharedKeys.v31976, maskMove62), (EN.Certificate.SharedKeys.v31976, maskMove79), (EN.Certificate.SharedKeys.v32025, maskMove63)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex2 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨759, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-183531) 67108864, #[(⟨6, 759, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6887, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39919, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48047, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48109, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48111, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43891, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48639, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05932, maskMove31), (EN.Certificate.SharedKeys.v18378, maskMove64), (EN.Certificate.SharedKeys.v18572, maskMove34), (EN.Certificate.SharedKeys.v18579, maskMove65), (EN.Certificate.SharedKeys.v19364, maskMove35), (EN.Certificate.SharedKeys.v22509, maskMove66), (EN.Certificate.SharedKeys.v22625, maskMove38), (EN.Certificate.SharedKeys.v22625, maskMove67), (EN.Certificate.SharedKeys.v23190, maskMove39), (EN.Certificate.SharedKeys.v26035, maskMove68), (EN.Certificate.SharedKeys.v26233, maskMove42), (EN.Certificate.SharedKeys.v26789, maskMove69), (EN.Certificate.SharedKeys.v26933, maskMove43), (EN.Certificate.SharedKeys.v30336, maskMove70), (EN.Certificate.SharedKeys.v30379, maskMove46), (EN.Certificate.SharedKeys.v30790, maskMove71), (EN.Certificate.SharedKeys.v30842, maskMove47), (EN.Certificate.SharedKeys.v26039, maskMove72), (EN.Certificate.SharedKeys.v26797, maskMove50), (EN.Certificate.SharedKeys.v26248, maskMove73), (EN.Certificate.SharedKeys.v26941, maskMove51), (EN.Certificate.SharedKeys.v30336, maskMove74), (EN.Certificate.SharedKeys.v30790, maskMove54), (EN.Certificate.SharedKeys.v30379, maskMove75), (EN.Certificate.SharedKeys.v30842, maskMove55), (EN.Certificate.SharedKeys.v31757, maskMove76), (EN.Certificate.SharedKeys.v31823, maskMove58), (EN.Certificate.SharedKeys.v31828, maskMove77), (EN.Certificate.SharedKeys.v31886, maskMove59), (EN.Certificate.SharedKeys.v31922, maskMove78), (EN.Certificate.SharedKeys.v31976, maskMove62), (EN.Certificate.SharedKeys.v31976, maskMove79), (EN.Certificate.SharedKeys.v32025, maskMove63)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex2 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨759, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-513411) 67108864, #[(⟨6, 759, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39534, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48627, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48629, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48629, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48631, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48636, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48639, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05931, maskMove31), (EN.Certificate.SharedKeys.v21971, maskMove80), (EN.Certificate.SharedKeys.v22411, maskMove40), (EN.Certificate.SharedKeys.v24305, maskMove81), (EN.Certificate.SharedKeys.v24386, maskMove41), (EN.Certificate.SharedKeys.v26035, maskMove68), (EN.Certificate.SharedKeys.v26233, maskMove42), (EN.Certificate.SharedKeys.v26789, maskMove69), (EN.Certificate.SharedKeys.v26933, maskMove43), (EN.Certificate.SharedKeys.v26039, maskMove82), (EN.Certificate.SharedKeys.v26248, maskMove44), (EN.Certificate.SharedKeys.v26797, maskMove83), (EN.Certificate.SharedKeys.v26941, maskMove45), (EN.Certificate.SharedKeys.v30336, maskMove70), (EN.Certificate.SharedKeys.v30379, maskMove46), (EN.Certificate.SharedKeys.v30790, maskMove71), (EN.Certificate.SharedKeys.v30842, maskMove47), (EN.Certificate.SharedKeys.v31643, maskMove84), (EN.Certificate.SharedKeys.v31684, maskMove56), (EN.Certificate.SharedKeys.v31684, maskMove85), (EN.Certificate.SharedKeys.v31724, maskMove57), (EN.Certificate.SharedKeys.v31757, maskMove76), (EN.Certificate.SharedKeys.v31823, maskMove58), (EN.Certificate.SharedKeys.v31828, maskMove77), (EN.Certificate.SharedKeys.v31886, maskMove59), (EN.Certificate.SharedKeys.v31757, maskMove86), (EN.Certificate.SharedKeys.v31828, maskMove60), (EN.Certificate.SharedKeys.v31823, maskMove87), (EN.Certificate.SharedKeys.v31886, maskMove61), (EN.Certificate.SharedKeys.v31922, maskMove78), (EN.Certificate.SharedKeys.v31976, maskMove62), (EN.Certificate.SharedKeys.v31976, maskMove79), (EN.Certificate.SharedKeys.v32025, maskMove63)]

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
  replayPatternAt 4 ⟨759, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-513411) 67108864, #[(⟨6, 759, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39534, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48627, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48629, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48629, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48631, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48636, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48639, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05931, maskMove31), (EN.Certificate.SharedKeys.v21971, maskMove80), (EN.Certificate.SharedKeys.v22411, maskMove40), (EN.Certificate.SharedKeys.v24305, maskMove81), (EN.Certificate.SharedKeys.v24386, maskMove41), (EN.Certificate.SharedKeys.v26035, maskMove68), (EN.Certificate.SharedKeys.v26233, maskMove42), (EN.Certificate.SharedKeys.v26789, maskMove69), (EN.Certificate.SharedKeys.v26933, maskMove43), (EN.Certificate.SharedKeys.v26039, maskMove82), (EN.Certificate.SharedKeys.v26248, maskMove44), (EN.Certificate.SharedKeys.v26797, maskMove83), (EN.Certificate.SharedKeys.v26941, maskMove45), (EN.Certificate.SharedKeys.v30336, maskMove70), (EN.Certificate.SharedKeys.v30379, maskMove46), (EN.Certificate.SharedKeys.v30790, maskMove71), (EN.Certificate.SharedKeys.v30842, maskMove47), (EN.Certificate.SharedKeys.v31643, maskMove84), (EN.Certificate.SharedKeys.v31684, maskMove56), (EN.Certificate.SharedKeys.v31684, maskMove85), (EN.Certificate.SharedKeys.v31724, maskMove57), (EN.Certificate.SharedKeys.v31757, maskMove76), (EN.Certificate.SharedKeys.v31823, maskMove58), (EN.Certificate.SharedKeys.v31828, maskMove77), (EN.Certificate.SharedKeys.v31886, maskMove59), (EN.Certificate.SharedKeys.v31757, maskMove86), (EN.Certificate.SharedKeys.v31828, maskMove60), (EN.Certificate.SharedKeys.v31823, maskMove87), (EN.Certificate.SharedKeys.v31886, maskMove61), (EN.Certificate.SharedKeys.v31922, maskMove78), (EN.Certificate.SharedKeys.v31976, maskMove62), (EN.Certificate.SharedKeys.v31976, maskMove79), (EN.Certificate.SharedKeys.v32025, maskMove63)]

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
  replayPatternAt 3 ⟨191, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-4602627) 67108864, #[(⟨5, 191, 3, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 191, 3, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 759, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5887, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6142, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6143, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02381, maskMove0), (EN.Certificate.SharedKeys.v05940, maskMove88), (EN.Certificate.SharedKeys.v06952, maskMove3), (EN.Certificate.SharedKeys.v09012, maskMove18), (EN.Certificate.SharedKeys.v09447, maskMove4), (EN.Certificate.SharedKeys.v09019, maskMove19), (EN.Certificate.SharedKeys.v09454, maskMove7), (EN.Certificate.SharedKeys.v12190, maskMove20), (EN.Certificate.SharedKeys.v12269, maskMove8), (EN.Certificate.SharedKeys.v13081, maskMove89), (EN.Certificate.SharedKeys.v13310, maskMove11), (EN.Certificate.SharedKeys.v13955, maskMove22), (EN.Certificate.SharedKeys.v14231, maskMove12), (EN.Certificate.SharedKeys.v13962, maskMove23), (EN.Certificate.SharedKeys.v14238, maskMove15), (EN.Certificate.SharedKeys.v14386, maskMove24), (EN.Certificate.SharedKeys.v14478, maskMove16)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-113547) 8388608, #[(⟨5, 191, 3, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 191, 3, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 639, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5887, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02386, maskMove0), (EN.Certificate.SharedKeys.v04682, maskMove1), (EN.Certificate.SharedKeys.v06951, maskMove2), (EN.Certificate.SharedKeys.v06952, maskMove3), (EN.Certificate.SharedKeys.v09447, maskMove4), (EN.Certificate.SharedKeys.v06963, maskMove5), (EN.Certificate.SharedKeys.v09452, maskMove6), (EN.Certificate.SharedKeys.v09454, maskMove7), (EN.Certificate.SharedKeys.v12269, maskMove8), (EN.Certificate.SharedKeys.v12468, maskMove9), (EN.Certificate.SharedKeys.v13309, maskMove10), (EN.Certificate.SharedKeys.v13310, maskMove11), (EN.Certificate.SharedKeys.v14231, maskMove12), (EN.Certificate.SharedKeys.v13315, maskMove13), (EN.Certificate.SharedKeys.v14236, maskMove14), (EN.Certificate.SharedKeys.v14238, maskMove15), (EN.Certificate.SharedKeys.v14478, maskMove16)]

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
  replayPatternAt 3 ⟨191, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-1888833) 33554432, #[(⟨5, 191, 3, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 191, 3, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 759, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5887, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 4, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 4, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02382, maskMove0), (EN.Certificate.SharedKeys.v05938, maskMove90), (EN.Certificate.SharedKeys.v06951, maskMove2), (EN.Certificate.SharedKeys.v09012, maskMove18), (EN.Certificate.SharedKeys.v09447, maskMove4), (EN.Certificate.SharedKeys.v09017, maskMove26), (EN.Certificate.SharedKeys.v09452, maskMove6), (EN.Certificate.SharedKeys.v12190, maskMove20), (EN.Certificate.SharedKeys.v12269, maskMove8), (EN.Certificate.SharedKeys.v13078, maskMove27), (EN.Certificate.SharedKeys.v13309, maskMove10), (EN.Certificate.SharedKeys.v13955, maskMove22), (EN.Certificate.SharedKeys.v14231, maskMove12), (EN.Certificate.SharedKeys.v13960, maskMove28), (EN.Certificate.SharedKeys.v14236, maskMove14), (EN.Certificate.SharedKeys.v14386, maskMove24), (EN.Certificate.SharedKeys.v14478, maskMove16)]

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
  replayPatternAt 3 ⟨191, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-415747) 33554432, #[(⟨5, 191, 3, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 191, 3, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 759, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5887, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 4, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02380, maskMove0), (EN.Certificate.SharedKeys.v05961, maskMove91), (EN.Certificate.SharedKeys.v06963, maskMove5), (EN.Certificate.SharedKeys.v09017, maskMove26), (EN.Certificate.SharedKeys.v09452, maskMove6), (EN.Certificate.SharedKeys.v09019, maskMove19), (EN.Certificate.SharedKeys.v09454, maskMove7), (EN.Certificate.SharedKeys.v12190, maskMove20), (EN.Certificate.SharedKeys.v12269, maskMove8), (EN.Certificate.SharedKeys.v13123, maskMove30), (EN.Certificate.SharedKeys.v13315, maskMove13), (EN.Certificate.SharedKeys.v13960, maskMove28), (EN.Certificate.SharedKeys.v14236, maskMove14), (EN.Certificate.SharedKeys.v13962, maskMove23), (EN.Certificate.SharedKeys.v14238, maskMove15), (EN.Certificate.SharedKeys.v14386, maskMove24), (EN.Certificate.SharedKeys.v14478, maskMove16)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-240031) 33554432, #[(⟨5, 191, 3, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 191, 3, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 5873, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 4, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02379, maskMove0), (EN.Certificate.SharedKeys.v11962, maskMove29), (EN.Certificate.SharedKeys.v12468, maskMove9), (EN.Certificate.SharedKeys.v13078, maskMove27), (EN.Certificate.SharedKeys.v13309, maskMove10), (EN.Certificate.SharedKeys.v13081, maskMove89), (EN.Certificate.SharedKeys.v13310, maskMove11), (EN.Certificate.SharedKeys.v13955, maskMove22), (EN.Certificate.SharedKeys.v14231, maskMove12), (EN.Certificate.SharedKeys.v13123, maskMove30), (EN.Certificate.SharedKeys.v13315, maskMove13), (EN.Certificate.SharedKeys.v13960, maskMove28), (EN.Certificate.SharedKeys.v14236, maskMove14), (EN.Certificate.SharedKeys.v13962, maskMove23), (EN.Certificate.SharedKeys.v14238, maskMove15), (EN.Certificate.SharedKeys.v14386, maskMove24), (EN.Certificate.SharedKeys.v14478, maskMove16)]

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
  replayPatternAt 4 ⟨759, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-398861) 33554432, #[(⟨6, 759, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39919, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05940, maskMove92), (EN.Certificate.SharedKeys.v16496, maskMove32), (EN.Certificate.SharedKeys.v17266, maskMove33), (EN.Certificate.SharedKeys.v18573, maskMove34), (EN.Certificate.SharedKeys.v19365, maskMove35), (EN.Certificate.SharedKeys.v18581, maskMove36), (EN.Certificate.SharedKeys.v19372, maskMove93), (EN.Certificate.SharedKeys.v22626, maskMove38), (EN.Certificate.SharedKeys.v23191, maskMove39), (EN.Certificate.SharedKeys.v22408, maskMove40), (EN.Certificate.SharedKeys.v24387, maskMove41), (EN.Certificate.SharedKeys.v26232, maskMove42), (EN.Certificate.SharedKeys.v26934, maskMove43), (EN.Certificate.SharedKeys.v26249, maskMove44), (EN.Certificate.SharedKeys.v26943, maskMove45), (EN.Certificate.SharedKeys.v30380, maskMove46), (EN.Certificate.SharedKeys.v30843, maskMove47), (EN.Certificate.SharedKeys.v24310, maskMove94), (EN.Certificate.SharedKeys.v24392, maskMove95), (EN.Certificate.SharedKeys.v26805, maskMove50), (EN.Certificate.SharedKeys.v26949, maskMove51), (EN.Certificate.SharedKeys.v26806, maskMove52), (EN.Certificate.SharedKeys.v26950, maskMove53), (EN.Certificate.SharedKeys.v30798, maskMove96), (EN.Certificate.SharedKeys.v30847, maskMove97), (EN.Certificate.SharedKeys.v31685, maskMove56), (EN.Certificate.SharedKeys.v31725, maskMove57), (EN.Certificate.SharedKeys.v31824, maskMove58), (EN.Certificate.SharedKeys.v31887, maskMove59), (EN.Certificate.SharedKeys.v31830, maskMove60), (EN.Certificate.SharedKeys.v31892, maskMove98), (EN.Certificate.SharedKeys.v31977, maskMove62), (EN.Certificate.SharedKeys.v32026, maskMove63)]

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

end EN.Certificate.ReplayDegreeRows.Rows06560
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06576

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
  level := 5
  source := 18903
  destination := 6887
  witness := ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 18935
  destination := 6895
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 149975
  destination := 39655
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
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
  source := 543191
  destination := 43891
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 543223
  destination := 43895
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 674263
  destination := 48045
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 674295
  destination := 48047
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1067479
  destination := 43891
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1067511
  destination := 44013
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1198551
  destination := 48045
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1198583
  destination := 48109
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1591767
  destination := 48628
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1591799
  destination := 48629
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1722839
  destination := 48636
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1722871
  destination := 48637
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 133591
  destination := 6887
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 133623
  destination := 6895
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 657879
  destination := 43891
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 657911
  destination := 43895
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1182167
  destination := 43891
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1182199
  destination := 44013
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1706455
  destination := 48628
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1706487
  destination := 48629
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 526807
  destination := 39534
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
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
  source := 1575383
  destination := 48624
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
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
  source := 1051095
  destination := 39534
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1051127
  destination := 41965
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 3
  source := 439
  destination := 191
  witness := ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 3
  source := 447
  destination := 255
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 3
  source := 503
  destination := 255
  witness := ⟨#[2, 0, 1, 3, 4], #[1, 2, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 3
  source := 511
  destination := 511
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 3
  source := 951
  destination := 255
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 3
  source := 959
  destination := 511
  witness := ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 3
  source := 1015
  destination := 511
  witness := ⟨#[3, 0, 1, 2, 4], #[1, 2, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 3
  source := 1023
  destination := 1023
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 3
  source := 695
  destination := 191
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 3
  source := 703
  destination := 255
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 3
  source := 759
  destination := 255
  witness := ⟨#[2, 0, 3, 1, 4], #[1, 3, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 3
  source := 767
  destination := 511
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 3
  source := 191
  destination := 191
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 3
  source := 255
  destination := 255
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 3
  source := 247
  destination := 191
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 8815
  destination := 759
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 8831
  destination := 767
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 9071
  destination := 1783
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 9087
  destination := 1791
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
  source := 10879
  destination := 1791
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 11119
  destination := 5879
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 11135
  destination := 5887
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 25199
  destination := 5950
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 25215
  destination := 5951
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 25455
  destination := 6014
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 25471
  destination := 6015
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 27247
  destination := 6014
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 27263
  destination := 6015
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 27503
  destination := 6142
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 27519
  destination := 6143
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 639
  destination := 639
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 895
  destination := 767
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 2687
  destination := 767
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 2943
  destination := 1791
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 4
  source := 17023
  destination := 5919
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 4
  source := 17279
  destination := 5951
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 4
  source := 19071
  destination := 5951
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 4
  source := 19327
  destination := 6015
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 4
  source := 879
  destination := 759
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 4
  source := 2927
  destination := 1783
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 4
  source := 17263
  destination := 5950
  witness := ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 4
  source := 19311
  destination := 6014
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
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
  source := 19055
  destination := 5950
  witness := ⟨#[2, 3, 0, 4, 1, 5], #[2, 4, 0, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 4
  source := 17007
  destination := 5873
  witness := ⟨#[1, 2, 3, 4, 0, 5], #[4, 0, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 4
  source := 2943
  destination := 1791
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 4
  source := 11135
  destination := 5887
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 4
  source := 8815
  destination := 759
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 4
  source := 25199
  destination := 5950
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨759, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-1585245) 67108864, #[(⟨6, 759, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3055, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39919, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05939, maskMove0), (EN.Certificate.SharedKeys.v16500, maskMove1), (EN.Certificate.SharedKeys.v17266, maskMove2), (EN.Certificate.SharedKeys.v18592, maskMove3), (EN.Certificate.SharedKeys.v19365, maskMove4), (EN.Certificate.SharedKeys.v18593, maskMove5), (EN.Certificate.SharedKeys.v19372, maskMove6), (EN.Certificate.SharedKeys.v22637, maskMove7), (EN.Certificate.SharedKeys.v23191, maskMove8), (EN.Certificate.SharedKeys.v24303, maskMove9), (EN.Certificate.SharedKeys.v24387, maskMove10), (EN.Certificate.SharedKeys.v26790, maskMove11), (EN.Certificate.SharedKeys.v26934, maskMove12), (EN.Certificate.SharedKeys.v26799, maskMove13), (EN.Certificate.SharedKeys.v26943, maskMove14), (EN.Certificate.SharedKeys.v30791, maskMove15), (EN.Certificate.SharedKeys.v30843, maskMove16), (EN.Certificate.SharedKeys.v22422, maskMove17), (EN.Certificate.SharedKeys.v24392, maskMove18), (EN.Certificate.SharedKeys.v26255, maskMove19), (EN.Certificate.SharedKeys.v26949, maskMove20), (EN.Certificate.SharedKeys.v26257, maskMove21), (EN.Certificate.SharedKeys.v26950, maskMove22), (EN.Certificate.SharedKeys.v30383, maskMove23), (EN.Certificate.SharedKeys.v30847, maskMove24), (EN.Certificate.SharedKeys.v31688, maskMove25), (EN.Certificate.SharedKeys.v31725, maskMove26), (EN.Certificate.SharedKeys.v31833, maskMove27), (EN.Certificate.SharedKeys.v31887, maskMove28), (EN.Certificate.SharedKeys.v31834, maskMove29), (EN.Certificate.SharedKeys.v31892, maskMove30), (EN.Certificate.SharedKeys.v31980, maskMove31), (EN.Certificate.SharedKeys.v32026, maskMove32)]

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
  replayPatternAt 4 ⟨759, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-7131) 8388608, #[(⟨6, 759, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6887, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39919, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05938, maskMove0), (EN.Certificate.SharedKeys.v18379, maskMove33), (EN.Certificate.SharedKeys.v18573, maskMove34), (EN.Certificate.SharedKeys.v18592, maskMove3), (EN.Certificate.SharedKeys.v19365, maskMove4), (EN.Certificate.SharedKeys.v22510, maskMove35), (EN.Certificate.SharedKeys.v22626, maskMove36), (EN.Certificate.SharedKeys.v22637, maskMove7), (EN.Certificate.SharedKeys.v23191, maskMove8), (EN.Certificate.SharedKeys.v26034, maskMove37), (EN.Certificate.SharedKeys.v26232, maskMove38), (EN.Certificate.SharedKeys.v26790, maskMove11), (EN.Certificate.SharedKeys.v26934, maskMove12), (EN.Certificate.SharedKeys.v30337, maskMove39), (EN.Certificate.SharedKeys.v30380, maskMove40), (EN.Certificate.SharedKeys.v30791, maskMove15), (EN.Certificate.SharedKeys.v30843, maskMove16), (EN.Certificate.SharedKeys.v26044, maskMove41), (EN.Certificate.SharedKeys.v26805, maskMove42), (EN.Certificate.SharedKeys.v26255, maskMove19), (EN.Certificate.SharedKeys.v26949, maskMove20), (EN.Certificate.SharedKeys.v30343, maskMove43), (EN.Certificate.SharedKeys.v30798, maskMove44), (EN.Certificate.SharedKeys.v30383, maskMove23), (EN.Certificate.SharedKeys.v30847, maskMove24), (EN.Certificate.SharedKeys.v31758, maskMove45), (EN.Certificate.SharedKeys.v31824, maskMove46), (EN.Certificate.SharedKeys.v31833, maskMove27), (EN.Certificate.SharedKeys.v31887, maskMove28), (EN.Certificate.SharedKeys.v31923, maskMove47), (EN.Certificate.SharedKeys.v31977, maskMove48), (EN.Certificate.SharedKeys.v31980, maskMove31), (EN.Certificate.SharedKeys.v32026, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨759, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-393863) 67108864, #[(⟨6, 759, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6887, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7151, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39655, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39919, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05937, maskMove0), (EN.Certificate.SharedKeys.v18383, maskMove49), (EN.Certificate.SharedKeys.v18581, maskMove50), (EN.Certificate.SharedKeys.v18593, maskMove5), (EN.Certificate.SharedKeys.v19372, maskMove6), (EN.Certificate.SharedKeys.v22510, maskMove35), (EN.Certificate.SharedKeys.v22626, maskMove36), (EN.Certificate.SharedKeys.v22637, maskMove7), (EN.Certificate.SharedKeys.v23191, maskMove8), (EN.Certificate.SharedKeys.v26040, maskMove51), (EN.Certificate.SharedKeys.v26249, maskMove52), (EN.Certificate.SharedKeys.v26799, maskMove13), (EN.Certificate.SharedKeys.v26943, maskMove14), (EN.Certificate.SharedKeys.v30337, maskMove39), (EN.Certificate.SharedKeys.v30380, maskMove40), (EN.Certificate.SharedKeys.v30791, maskMove15), (EN.Certificate.SharedKeys.v30843, maskMove16), (EN.Certificate.SharedKeys.v26046, maskMove53), (EN.Certificate.SharedKeys.v26806, maskMove54), (EN.Certificate.SharedKeys.v26257, maskMove21), (EN.Certificate.SharedKeys.v26950, maskMove22), (EN.Certificate.SharedKeys.v30343, maskMove43), (EN.Certificate.SharedKeys.v30798, maskMove44), (EN.Certificate.SharedKeys.v30383, maskMove23), (EN.Certificate.SharedKeys.v30847, maskMove24), (EN.Certificate.SharedKeys.v31763, maskMove55), (EN.Certificate.SharedKeys.v31830, maskMove56), (EN.Certificate.SharedKeys.v31834, maskMove29), (EN.Certificate.SharedKeys.v31892, maskMove30), (EN.Certificate.SharedKeys.v31923, maskMove47), (EN.Certificate.SharedKeys.v31977, maskMove48), (EN.Certificate.SharedKeys.v31980, maskMove31), (EN.Certificate.SharedKeys.v32026, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00759.vertex3 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨759, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (42269) 16777216, #[(⟨6, 759, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39534, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05936, maskMove0), (EN.Certificate.SharedKeys.v21968, maskMove57), (EN.Certificate.SharedKeys.v22408, maskMove58), (EN.Certificate.SharedKeys.v24303, maskMove9), (EN.Certificate.SharedKeys.v24387, maskMove10), (EN.Certificate.SharedKeys.v26034, maskMove37), (EN.Certificate.SharedKeys.v26232, maskMove38), (EN.Certificate.SharedKeys.v26790, maskMove11), (EN.Certificate.SharedKeys.v26934, maskMove12), (EN.Certificate.SharedKeys.v26040, maskMove51), (EN.Certificate.SharedKeys.v26249, maskMove52), (EN.Certificate.SharedKeys.v26799, maskMove13), (EN.Certificate.SharedKeys.v26943, maskMove14), (EN.Certificate.SharedKeys.v30337, maskMove39), (EN.Certificate.SharedKeys.v30380, maskMove40), (EN.Certificate.SharedKeys.v30791, maskMove15), (EN.Certificate.SharedKeys.v30843, maskMove16), (EN.Certificate.SharedKeys.v31644, maskMove59), (EN.Certificate.SharedKeys.v31685, maskMove60), (EN.Certificate.SharedKeys.v31688, maskMove25), (EN.Certificate.SharedKeys.v31725, maskMove26), (EN.Certificate.SharedKeys.v31758, maskMove45), (EN.Certificate.SharedKeys.v31824, maskMove46), (EN.Certificate.SharedKeys.v31833, maskMove27), (EN.Certificate.SharedKeys.v31887, maskMove28), (EN.Certificate.SharedKeys.v31763, maskMove55), (EN.Certificate.SharedKeys.v31830, maskMove56), (EN.Certificate.SharedKeys.v31834, maskMove29), (EN.Certificate.SharedKeys.v31892, maskMove30), (EN.Certificate.SharedKeys.v31923, maskMove47), (EN.Certificate.SharedKeys.v31977, maskMove48), (EN.Certificate.SharedKeys.v31980, maskMove31), (EN.Certificate.SharedKeys.v32026, maskMove32)]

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
  replayPatternAt 4 ⟨759, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (207051) 33554432, #[(⟨6, 759, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 759, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39534, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43891, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48047, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48636, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48637, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05935, maskMove0), (EN.Certificate.SharedKeys.v21976, maskMove61), (EN.Certificate.SharedKeys.v24310, maskMove62), (EN.Certificate.SharedKeys.v22422, maskMove17), (EN.Certificate.SharedKeys.v24392, maskMove18), (EN.Certificate.SharedKeys.v26044, maskMove41), (EN.Certificate.SharedKeys.v26805, maskMove42), (EN.Certificate.SharedKeys.v26255, maskMove19), (EN.Certificate.SharedKeys.v26949, maskMove20), (EN.Certificate.SharedKeys.v26046, maskMove53), (EN.Certificate.SharedKeys.v26806, maskMove54), (EN.Certificate.SharedKeys.v26257, maskMove21), (EN.Certificate.SharedKeys.v26950, maskMove22), (EN.Certificate.SharedKeys.v30343, maskMove43), (EN.Certificate.SharedKeys.v30798, maskMove44), (EN.Certificate.SharedKeys.v30383, maskMove23), (EN.Certificate.SharedKeys.v30847, maskMove24), (EN.Certificate.SharedKeys.v31644, maskMove59), (EN.Certificate.SharedKeys.v31685, maskMove60), (EN.Certificate.SharedKeys.v31688, maskMove25), (EN.Certificate.SharedKeys.v31725, maskMove26), (EN.Certificate.SharedKeys.v31758, maskMove45), (EN.Certificate.SharedKeys.v31824, maskMove46), (EN.Certificate.SharedKeys.v31833, maskMove27), (EN.Certificate.SharedKeys.v31887, maskMove28), (EN.Certificate.SharedKeys.v31763, maskMove55), (EN.Certificate.SharedKeys.v31830, maskMove56), (EN.Certificate.SharedKeys.v31834, maskMove29), (EN.Certificate.SharedKeys.v31892, maskMove30), (EN.Certificate.SharedKeys.v31923, maskMove47), (EN.Certificate.SharedKeys.v31977, maskMove48), (EN.Certificate.SharedKeys.v31980, maskMove31), (EN.Certificate.SharedKeys.v32026, maskMove32)]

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
  replayPatternAt 2 ⟨63, (0, 1), (0, 2), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-2024929) 67108864, #[(⟨4, 63, 0, 1, #[0, 0, 1, 1]⟩, 1), (⟨4, 63, 0, 1, #[0, 0, 2, 1]⟩, -1), (⟨5, 191, 0, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 5, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 511, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 1023, 0, 1, #[0, 0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00701, maskMove63), (EN.Certificate.SharedKeys.v02341, maskMove64), (EN.Certificate.SharedKeys.v03298, maskMove65), (EN.Certificate.SharedKeys.v03405, maskMove66), (EN.Certificate.SharedKeys.v03658, maskMove67), (EN.Certificate.SharedKeys.v03462, maskMove68), (EN.Certificate.SharedKeys.v03678, maskMove69), (EN.Certificate.SharedKeys.v03743, maskMove70), (EN.Certificate.SharedKeys.v03772, maskMove71)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 2 ⟨63, (0, 1), (0, 2), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-61751) 8388608, #[(⟨4, 63, 0, 1, #[0, 0, 1, 1]⟩, 1), (⟨4, 63, 0, 1, #[0, 0, 1, 2]⟩, -1), (⟨5, 191, 4, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 5, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 1023, 0, 1, #[0, 0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00699, maskMove63), (EN.Certificate.SharedKeys.v02417, maskMove72), (EN.Certificate.SharedKeys.v03365, maskMove73), (EN.Certificate.SharedKeys.v03455, maskMove74), (EN.Certificate.SharedKeys.v03673, maskMove75), (EN.Certificate.SharedKeys.v03462, maskMove68), (EN.Certificate.SharedKeys.v03678, maskMove69), (EN.Certificate.SharedKeys.v03743, maskMove70), (EN.Certificate.SharedKeys.v03772, maskMove71)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex3 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 2 ⟨63, (0, 1), (0, 2), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-1614055) 67108864, #[(⟨4, 63, 0, 1, #[0, 0, 1, 1]⟩, 1), (⟨4, 63, 0, 1, #[1, 0, 1, 1]⟩, -1), (⟨5, 191, 0, 1, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 255, 0, 1, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 511, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 511, 0, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 1023, 0, 1, #[0, 0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00710, maskMove63), (EN.Certificate.SharedKeys.v02300, maskMove76), (EN.Certificate.SharedKeys.v03294, maskMove77), (EN.Certificate.SharedKeys.v03298, maskMove65), (EN.Certificate.SharedKeys.v03658, maskMove67), (EN.Certificate.SharedKeys.v03365, maskMove73), (EN.Certificate.SharedKeys.v03673, maskMove75), (EN.Certificate.SharedKeys.v03678, maskMove69), (EN.Certificate.SharedKeys.v03772, maskMove71)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 2 ⟨63, (0, 1), (0, 2), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-610675) 33554432, #[(⟨4, 63, 0, 1, #[0, 0, 1, 1]⟩, 1), (⟨4, 63, 0, 1, #[0, 1, 1, 1]⟩, -1), (⟨5, 191, 0, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 255, 1, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 511, 2, 5, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 511, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 511, 0, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 1023, 0, 1, #[0, 0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00704, maskMove63), (EN.Certificate.SharedKeys.v02332, maskMove78), (EN.Certificate.SharedKeys.v03294, maskMove77), (EN.Certificate.SharedKeys.v03405, maskMove66), (EN.Certificate.SharedKeys.v03658, maskMove67), (EN.Certificate.SharedKeys.v03455, maskMove74), (EN.Certificate.SharedKeys.v03673, maskMove75), (EN.Certificate.SharedKeys.v03743, maskMove70), (EN.Certificate.SharedKeys.v03772, maskMove71)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨191, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (404869) 67108864, #[(⟨5, 191, 4, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 191, 4, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 759, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5879, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5887, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 9, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 9, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 10, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 10, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6142, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02409, maskMove76), (EN.Certificate.SharedKeys.v05947, maskMove79), (EN.Certificate.SharedKeys.v06991, maskMove80), (EN.Certificate.SharedKeys.v09038, maskMove81), (EN.Certificate.SharedKeys.v09465, maskMove82), (EN.Certificate.SharedKeys.v09066, maskMove83), (EN.Certificate.SharedKeys.v09485, maskMove84), (EN.Certificate.SharedKeys.v12207, maskMove85), (EN.Certificate.SharedKeys.v12279, maskMove86), (EN.Certificate.SharedKeys.v13104, maskMove87), (EN.Certificate.SharedKeys.v13380, maskMove88), (EN.Certificate.SharedKeys.v14034, maskMove89), (EN.Certificate.SharedKeys.v14310, maskMove90), (EN.Certificate.SharedKeys.v14048, maskMove91), (EN.Certificate.SharedKeys.v14324, maskMove92), (EN.Certificate.SharedKeys.v14396, maskMove93), (EN.Certificate.SharedKeys.v14488, maskMove94)]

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
  replayPatternAt 3 ⟨191, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (50091) 33554432, #[(⟨5, 191, 4, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 191, 4, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 639, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5887, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5919, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 9, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 9, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 9, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 10, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02417, maskMove76), (EN.Certificate.SharedKeys.v04691, maskMove95), (EN.Certificate.SharedKeys.v06976, maskMove96), (EN.Certificate.SharedKeys.v06989, maskMove97), (EN.Certificate.SharedKeys.v09464, maskMove98), (EN.Certificate.SharedKeys.v06991, maskMove80), (EN.Certificate.SharedKeys.v09465, maskMove82), (EN.Certificate.SharedKeys.v09485, maskMove84), (EN.Certificate.SharedKeys.v12279, maskMove86), (EN.Certificate.SharedKeys.v12513, maskMove99), (EN.Certificate.SharedKeys.v13372, maskMove100), (EN.Certificate.SharedKeys.v13378, maskMove101), (EN.Certificate.SharedKeys.v14309, maskMove102), (EN.Certificate.SharedKeys.v13380, maskMove88), (EN.Certificate.SharedKeys.v14310, maskMove90), (EN.Certificate.SharedKeys.v14324, maskMove92), (EN.Certificate.SharedKeys.v14488, maskMove94)]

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
  replayPatternAt 3 ⟨191, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (62493) 16777216, #[(⟨5, 191, 4, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 191, 4, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 759, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5887, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 9, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 9, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02413, maskMove76), (EN.Certificate.SharedKeys.v05915, maskMove103), (EN.Certificate.SharedKeys.v06976, maskMove96), (EN.Certificate.SharedKeys.v09037, maskMove104), (EN.Certificate.SharedKeys.v09464, maskMove98), (EN.Certificate.SharedKeys.v09038, maskMove81), (EN.Certificate.SharedKeys.v09465, maskMove82), (EN.Certificate.SharedKeys.v12207, maskMove85), (EN.Certificate.SharedKeys.v12279, maskMove86), (EN.Certificate.SharedKeys.v13064, maskMove105), (EN.Certificate.SharedKeys.v13372, maskMove100), (EN.Certificate.SharedKeys.v14033, maskMove106), (EN.Certificate.SharedKeys.v14309, maskMove102), (EN.Certificate.SharedKeys.v14034, maskMove89), (EN.Certificate.SharedKeys.v14310, maskMove90), (EN.Certificate.SharedKeys.v14396, maskMove93), (EN.Certificate.SharedKeys.v14488, maskMove94)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨191, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-2339027) 67108864, #[(⟨5, 191, 4, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 191, 4, 5, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 759, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5887, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 10, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 9, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 10, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02410, maskMove76), (EN.Certificate.SharedKeys.v05944, maskMove107), (EN.Certificate.SharedKeys.v06989, maskMove97), (EN.Certificate.SharedKeys.v09037, maskMove104), (EN.Certificate.SharedKeys.v09464, maskMove98), (EN.Certificate.SharedKeys.v09066, maskMove83), (EN.Certificate.SharedKeys.v09485, maskMove84), (EN.Certificate.SharedKeys.v12207, maskMove85), (EN.Certificate.SharedKeys.v12279, maskMove86), (EN.Certificate.SharedKeys.v13100, maskMove108), (EN.Certificate.SharedKeys.v13378, maskMove101), (EN.Certificate.SharedKeys.v14033, maskMove106), (EN.Certificate.SharedKeys.v14309, maskMove102), (EN.Certificate.SharedKeys.v14048, maskMove91), (EN.Certificate.SharedKeys.v14324, maskMove92), (EN.Certificate.SharedKeys.v14396, maskMove93), (EN.Certificate.SharedKeys.v14488, maskMove94)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex2 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨191, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-3877) 8388608, #[(⟨5, 191, 4, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 191, 4, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 5873, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5950, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 9, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 9, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 9, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 10, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 9, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 10, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6142, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02408, maskMove76), (EN.Certificate.SharedKeys.v12015, maskMove109), (EN.Certificate.SharedKeys.v12513, maskMove99), (EN.Certificate.SharedKeys.v13064, maskMove105), (EN.Certificate.SharedKeys.v13372, maskMove100), (EN.Certificate.SharedKeys.v13100, maskMove108), (EN.Certificate.SharedKeys.v13378, maskMove101), (EN.Certificate.SharedKeys.v14033, maskMove106), (EN.Certificate.SharedKeys.v14309, maskMove102), (EN.Certificate.SharedKeys.v13104, maskMove87), (EN.Certificate.SharedKeys.v13380, maskMove88), (EN.Certificate.SharedKeys.v14034, maskMove89), (EN.Certificate.SharedKeys.v14310, maskMove90), (EN.Certificate.SharedKeys.v14048, maskMove91), (EN.Certificate.SharedKeys.v14324, maskMove92), (EN.Certificate.SharedKeys.v14396, maskMove93), (EN.Certificate.SharedKeys.v14488, maskMove94)]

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
  replayPatternAt 3 ⟨191, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-68495) 33554432, #[(⟨5, 191, 0, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 191, 0, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 639, 0, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5887, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5919, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 2, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 1, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02341, maskMove76), (EN.Certificate.SharedKeys.v04660, maskMove95), (EN.Certificate.SharedKeys.v06839, maskMove96), (EN.Certificate.SharedKeys.v06885, maskMove97), (EN.Certificate.SharedKeys.v09384, maskMove110), (EN.Certificate.SharedKeys.v06908, maskMove80), (EN.Certificate.SharedKeys.v09392, maskMove82), (EN.Certificate.SharedKeys.v09429, maskMove84), (EN.Certificate.SharedKeys.v12252, maskMove111), (EN.Certificate.SharedKeys.v12488, maskMove99), (EN.Certificate.SharedKeys.v13222, maskMove100), (EN.Certificate.SharedKeys.v13269, maskMove101), (EN.Certificate.SharedKeys.v14152, maskMove102), (EN.Certificate.SharedKeys.v13285, maskMove88), (EN.Certificate.SharedKeys.v14160, maskMove90), (EN.Certificate.SharedKeys.v14205, maskMove92), (EN.Certificate.SharedKeys.v14455, maskMove94)]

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
  replayPatternAt 3 ⟨191, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (91199) 67108864, #[(⟨5, 191, 0, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 191, 0, 4, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 759, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5887, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5950, 2, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6142, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02329, maskMove76), (EN.Certificate.SharedKeys.v05946, maskMove112), (EN.Certificate.SharedKeys.v06908, maskMove80), (EN.Certificate.SharedKeys.v08946, maskMove81), (EN.Certificate.SharedKeys.v09392, maskMove82), (EN.Certificate.SharedKeys.v08992, maskMove83), (EN.Certificate.SharedKeys.v09429, maskMove84), (EN.Certificate.SharedKeys.v12158, maskMove85), (EN.Certificate.SharedKeys.v12252, maskMove111), (EN.Certificate.SharedKeys.v13102, maskMove113), (EN.Certificate.SharedKeys.v13285, maskMove88), (EN.Certificate.SharedKeys.v13884, maskMove89), (EN.Certificate.SharedKeys.v14160, maskMove90), (EN.Certificate.SharedKeys.v13929, maskMove91), (EN.Certificate.SharedKeys.v14205, maskMove92), (EN.Certificate.SharedKeys.v14363, maskMove93), (EN.Certificate.SharedKeys.v14455, maskMove94)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06576
end
