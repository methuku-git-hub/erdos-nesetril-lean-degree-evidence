module
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayMaskMoves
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
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows03712

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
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
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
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
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 3
  source := 695
  destination := 191
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 3
  source := 703
  destination := 255
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 3
  source := 951
  destination := 255
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 3
  source := 959
  destination := 511
  witness := ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 3
  source := 191
  destination := 191
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 639
  destination := 639
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 4
  source := 895
  destination := 767
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 2687
  destination := 767
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 4
  source := 2943
  destination := 1791
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 8831
  destination := 767
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 9087
  destination := 1791
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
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
  source := 11135
  destination := 5887
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 17023
  destination := 5919
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 17279
  destination := 5951
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 19071
  destination := 5951
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 19327
  destination := 6015
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 25215
  destination := 5951
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 25471
  destination := 6015
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 27263
  destination := 6015
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 27519
  destination := 6143
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 879
  destination := 759
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 4
  source := 2927
  destination := 1783
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 4
  source := 9071
  destination := 1783
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 4
  source := 11119
  destination := 5879
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 4
  source := 17263
  destination := 5950
  witness := ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 4
  source := 19311
  destination := 6014
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 4
  source := 25455
  destination := 6014
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 4
  source := 27503
  destination := 6142
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 4
  source := 2671
  destination := 759
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 4
  source := 10863
  destination := 1783
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 4
  source := 19055
  destination := 5950
  witness := ⟨#[2, 3, 0, 4, 1, 5], #[2, 4, 0, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 4
  source := 27247
  destination := 6014
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 4
  source := 8815
  destination := 759
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 4
  source := 25199
  destination := 5950
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 4
  source := 17007
  destination := 5873
  witness := ⟨#[1, 2, 3, 4, 0, 5], #[4, 0, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 2303
  destination := 2303
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 3327
  destination := 2559
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 18687
  destination := 2559
  witness := ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 19711
  destination := 6655
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 133375
  destination := 2559
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 134399
  destination := 6655
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 149759
  destination := 6655
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 150783
  destination := 39423
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 526591
  destination := 39487
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 527615
  destination := 39551
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 542975
  destination := 39551
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 543999
  destination := 39679
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 657663
  destination := 39551
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 658687
  destination := 39679
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 674047
  destination := 39679
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 675071
  destination := 39935
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1050879
  destination := 39487
  witness := ⟨#[0, 2, 3, 4, 6, 1, 5], #[0, 5, 1, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1051903
  destination := 39551
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1067263
  destination := 39551
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 1068287
  destination := 39679
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 1181951
  destination := 39551
  witness := ⟨#[0, 3, 4, 2, 6, 5, 1], #[0, 6, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 1182975
  destination := 39679
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 1198335
  destination := 39679
  witness := ⟨#[0, 4, 2, 3, 6, 5, 1], #[0, 6, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 1199359
  destination := 39935
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 1575167
  destination := 40511
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1576191
  destination := 40575
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1591551
  destination := 40575
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1592575
  destination := 40703
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1706239
  destination := 40575
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1707263
  destination := 40703
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1722623
  destination := 40703
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1723647
  destination := 40959
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 3295
  destination := 2551
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 19679
  destination := 6647
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 134367
  destination := 6647
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 150751
  destination := 39415
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 527583
  destination := 39550
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 543967
  destination := 39678
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 658655
  destination := 39678
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 675039
  destination := 39934
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1051871
  destination := 39550
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 1068255
  destination := 39678
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1182943
  destination := 39678
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1199327
  destination := 39934
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 1576159
  destination := 40574
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 1592543
  destination := 40702
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 1707231
  destination := 40702
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 1723615
  destination := 40958
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 18655
  destination := 2551
  witness := ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 149727
  destination := 6647
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 542943
  destination := 39550
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 674015
  destination := 39678
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 1067231
  destination := 39550
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 1198303
  destination := 39678
  witness := ⟨#[0, 4, 2, 3, 6, 5, 1], #[0, 6, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 1591519
  destination := 40574
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 1722591
  destination := 40702
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 5
  source := 133343
  destination := 2551
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 5
  source := 657631
  destination := 39550
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 5
  source := 1181919
  destination := 39550
  witness := ⟨#[0, 3, 4, 2, 6, 5, 1], #[0, 6, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 5
  source := 1706207
  destination := 40574
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 4
  source := 639
  destination := 639
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 5
  source := 526559
  destination := 39471
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 5
  source := 1575135
  destination := 40510
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 3
  source := 695
  destination := 191
  witness := ⟨#[2, 3, 1, 0, 4], #[3, 2, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 3
  source := 959
  destination := 511
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 3
  source := 1015
  destination := 511
  witness := ⟨#[3, 2, 0, 1, 4], #[2, 3, 1, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 3
  source := 439
  destination := 191
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 3
  source := 447
  destination := 255
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 2 ⟨63, (0, 1), (0, 2), #[0, 0, 2, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-369031) 16777216, #[(⟨4, 63, 0, 1, #[0, 0, 2, 0]⟩, 1), (⟨4, 63, 0, 1, #[0, 1, 2, 0]⟩, -1), (⟨5, 191, 0, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 255, 1, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 511, 0, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 511, 2, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 1023, 0, 1, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00705, maskMove0), (EN.Certificate.SharedKeys.v02333, maskMove1), (EN.Certificate.SharedKeys.v03295, maskMove2), (EN.Certificate.SharedKeys.v03407, maskMove3), (EN.Certificate.SharedKeys.v03659, maskMove4), (EN.Certificate.SharedKeys.v03448, maskMove5), (EN.Certificate.SharedKeys.v03670, maskMove6), (EN.Certificate.SharedKeys.v03744, maskMove7), (EN.Certificate.SharedKeys.v03773, maskMove8)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowMaskMovesOK pattern0 sizeOK0 1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 2 ⟨63, (0, 1), (0, 2), #[0, 0, 2, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-2651513) 67108864, #[(⟨4, 63, 0, 1, #[0, 0, 2, 0]⟩, 1), (⟨4, 63, 0, 1, #[0, 0, 2, 1]⟩, -1), (⟨5, 191, 4, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 255, 1, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 511, 2, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 511, 0, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 1023, 0, 1, #[0, 0, 2, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00701, maskMove0), (EN.Certificate.SharedKeys.v02409, maskMove9), (EN.Certificate.SharedKeys.v03361, maskMove10), (EN.Certificate.SharedKeys.v03448, maskMove5), (EN.Certificate.SharedKeys.v03670, maskMove6), (EN.Certificate.SharedKeys.v03463, maskMove11), (EN.Certificate.SharedKeys.v03679, maskMove12), (EN.Certificate.SharedKeys.v03744, maskMove7), (EN.Certificate.SharedKeys.v03773, maskMove8)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowMaskMovesOK pattern1 sizeOK1 3 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-1030363) 67108864, #[(⟨5, 191, 0, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02344, maskMove13), (EN.Certificate.SharedKeys.v04663, maskMove14), (EN.Certificate.SharedKeys.v06842, maskMove15), (EN.Certificate.SharedKeys.v06888, maskMove16), (EN.Certificate.SharedKeys.v09387, maskMove17), (EN.Certificate.SharedKeys.v06909, maskMove18), (EN.Certificate.SharedKeys.v09394, maskMove19), (EN.Certificate.SharedKeys.v09431, maskMove20), (EN.Certificate.SharedKeys.v12255, maskMove21), (EN.Certificate.SharedKeys.v12491, maskMove22), (EN.Certificate.SharedKeys.v13226, maskMove23), (EN.Certificate.SharedKeys.v13273, maskMove24), (EN.Certificate.SharedKeys.v14156, maskMove25), (EN.Certificate.SharedKeys.v13287, maskMove26), (EN.Certificate.SharedKeys.v14163, maskMove27), (EN.Certificate.SharedKeys.v14208, maskMove28), (EN.Certificate.SharedKeys.v14459, maskMove29)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowMaskMovesOK pattern2 sizeOK2 0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-106203) 67108864, #[(⟨5, 191, 0, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 759, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02343, maskMove13), (EN.Certificate.SharedKeys.v05893, maskMove30), (EN.Certificate.SharedKeys.v06842, maskMove15), (EN.Certificate.SharedKeys.v08941, maskMove31), (EN.Certificate.SharedKeys.v09387, maskMove17), (EN.Certificate.SharedKeys.v08948, maskMove32), (EN.Certificate.SharedKeys.v09394, maskMove19), (EN.Certificate.SharedKeys.v12161, maskMove33), (EN.Certificate.SharedKeys.v12255, maskMove21), (EN.Certificate.SharedKeys.v13038, maskMove34), (EN.Certificate.SharedKeys.v13226, maskMove23), (EN.Certificate.SharedKeys.v13880, maskMove35), (EN.Certificate.SharedKeys.v14156, maskMove25), (EN.Certificate.SharedKeys.v13887, maskMove36), (EN.Certificate.SharedKeys.v14163, maskMove27), (EN.Certificate.SharedKeys.v14367, maskMove37), (EN.Certificate.SharedKeys.v14459, maskMove29)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowMaskMovesOK pattern3 sizeOK3 1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (43137) 33554432, #[(⟨5, 191, 0, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 759, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02342, maskMove13), (EN.Certificate.SharedKeys.v05929, maskMove38), (EN.Certificate.SharedKeys.v06888, maskMove16), (EN.Certificate.SharedKeys.v08941, maskMove31), (EN.Certificate.SharedKeys.v09387, maskMove17), (EN.Certificate.SharedKeys.v08994, maskMove39), (EN.Certificate.SharedKeys.v09431, maskMove20), (EN.Certificate.SharedKeys.v12161, maskMove33), (EN.Certificate.SharedKeys.v12255, maskMove21), (EN.Certificate.SharedKeys.v13093, maskMove40), (EN.Certificate.SharedKeys.v13273, maskMove24), (EN.Certificate.SharedKeys.v13880, maskMove35), (EN.Certificate.SharedKeys.v14156, maskMove25), (EN.Certificate.SharedKeys.v13932, maskMove41), (EN.Certificate.SharedKeys.v14208, maskMove28), (EN.Certificate.SharedKeys.v14367, maskMove37), (EN.Certificate.SharedKeys.v14459, maskMove29)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowMaskMovesOK pattern4 sizeOK4 2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-57721) 33554432, #[(⟨5, 191, 0, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 759, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02341, maskMove13), (EN.Certificate.SharedKeys.v05947, maskMove42), (EN.Certificate.SharedKeys.v06909, maskMove18), (EN.Certificate.SharedKeys.v08948, maskMove32), (EN.Certificate.SharedKeys.v09394, maskMove19), (EN.Certificate.SharedKeys.v08994, maskMove39), (EN.Certificate.SharedKeys.v09431, maskMove20), (EN.Certificate.SharedKeys.v12161, maskMove33), (EN.Certificate.SharedKeys.v12255, maskMove21), (EN.Certificate.SharedKeys.v13104, maskMove43), (EN.Certificate.SharedKeys.v13287, maskMove26), (EN.Certificate.SharedKeys.v13887, maskMove36), (EN.Certificate.SharedKeys.v14163, maskMove27), (EN.Certificate.SharedKeys.v13932, maskMove41), (EN.Certificate.SharedKeys.v14208, maskMove28), (EN.Certificate.SharedKeys.v14367, maskMove37), (EN.Certificate.SharedKeys.v14459, maskMove29)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowMaskMovesOK pattern5 sizeOK5 3 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-839467) 67108864, #[(⟨5, 191, 0, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 5873, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02340, maskMove13), (EN.Certificate.SharedKeys.v11999, maskMove44), (EN.Certificate.SharedKeys.v12491, maskMove22), (EN.Certificate.SharedKeys.v13038, maskMove34), (EN.Certificate.SharedKeys.v13226, maskMove23), (EN.Certificate.SharedKeys.v13093, maskMove40), (EN.Certificate.SharedKeys.v13273, maskMove24), (EN.Certificate.SharedKeys.v13880, maskMove35), (EN.Certificate.SharedKeys.v14156, maskMove25), (EN.Certificate.SharedKeys.v13104, maskMove43), (EN.Certificate.SharedKeys.v13287, maskMove26), (EN.Certificate.SharedKeys.v13887, maskMove36), (EN.Certificate.SharedKeys.v14163, maskMove27), (EN.Certificate.SharedKeys.v13932, maskMove41), (EN.Certificate.SharedKeys.v14208, maskMove28), (EN.Certificate.SharedKeys.v14367, maskMove37), (EN.Certificate.SharedKeys.v14459, maskMove29)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowMaskMovesOK pattern6 sizeOK6 4 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨639, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-1129) 8388608, #[(⟨6, 639, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2303, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39423, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39935, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40511, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04663, maskMove14), (EN.Certificate.SharedKeys.v16169, maskMove45), (EN.Certificate.SharedKeys.v16645, maskMove46), (EN.Certificate.SharedKeys.v16652, maskMove47), (EN.Certificate.SharedKeys.v17899, maskMove48), (EN.Certificate.SharedKeys.v16655, maskMove49), (EN.Certificate.SharedKeys.v17900, maskMove50), (EN.Certificate.SharedKeys.v17906, maskMove51), (EN.Certificate.SharedKeys.v21613, maskMove52), (EN.Certificate.SharedKeys.v21743, maskMove53), (EN.Certificate.SharedKeys.v22450, maskMove54), (EN.Certificate.SharedKeys.v22458, maskMove55), (EN.Certificate.SharedKeys.v23135, maskMove56), (EN.Certificate.SharedKeys.v22460, maskMove57), (EN.Certificate.SharedKeys.v23136, maskMove58), (EN.Certificate.SharedKeys.v23144, maskMove59), (EN.Certificate.SharedKeys.v23462, maskMove60), (EN.Certificate.SharedKeys.v21743, maskMove61), (EN.Certificate.SharedKeys.v22450, maskMove62), (EN.Certificate.SharedKeys.v22458, maskMove63), (EN.Certificate.SharedKeys.v23135, maskMove64), (EN.Certificate.SharedKeys.v22460, maskMove65), (EN.Certificate.SharedKeys.v23136, maskMove66), (EN.Certificate.SharedKeys.v23144, maskMove67), (EN.Certificate.SharedKeys.v23462, maskMove68), (EN.Certificate.SharedKeys.v23599, maskMove69), (EN.Certificate.SharedKeys.v23884, maskMove70), (EN.Certificate.SharedKeys.v23891, maskMove71), (EN.Certificate.SharedKeys.v24068, maskMove72), (EN.Certificate.SharedKeys.v23893, maskMove73), (EN.Certificate.SharedKeys.v24069, maskMove74), (EN.Certificate.SharedKeys.v24076, maskMove75), (EN.Certificate.SharedKeys.v24123, maskMove76)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowMaskMovesOK pattern7 sizeOK7 0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨639, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (385541) 67108864, #[(⟨6, 639, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39423, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39934, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39935, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40574, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40958, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04662, maskMove14), (EN.Certificate.SharedKeys.v16488, maskMove77), (EN.Certificate.SharedKeys.v16645, maskMove46), (EN.Certificate.SharedKeys.v17827, maskMove78), (EN.Certificate.SharedKeys.v17899, maskMove48), (EN.Certificate.SharedKeys.v17828, maskMove79), (EN.Certificate.SharedKeys.v17900, maskMove50), (EN.Certificate.SharedKeys.v21596, maskMove80), (EN.Certificate.SharedKeys.v21613, maskMove52), (EN.Certificate.SharedKeys.v22402, maskMove81), (EN.Certificate.SharedKeys.v22450, maskMove54), (EN.Certificate.SharedKeys.v23084, maskMove82), (EN.Certificate.SharedKeys.v23135, maskMove56), (EN.Certificate.SharedKeys.v23085, maskMove83), (EN.Certificate.SharedKeys.v23136, maskMove58), (EN.Certificate.SharedKeys.v23428, maskMove84), (EN.Certificate.SharedKeys.v23462, maskMove60), (EN.Certificate.SharedKeys.v22402, maskMove85), (EN.Certificate.SharedKeys.v22450, maskMove62), (EN.Certificate.SharedKeys.v23084, maskMove86), (EN.Certificate.SharedKeys.v23135, maskMove64), (EN.Certificate.SharedKeys.v23085, maskMove87), (EN.Certificate.SharedKeys.v23136, maskMove66), (EN.Certificate.SharedKeys.v23428, maskMove88), (EN.Certificate.SharedKeys.v23462, maskMove68), (EN.Certificate.SharedKeys.v23842, maskMove89), (EN.Certificate.SharedKeys.v23884, maskMove70), (EN.Certificate.SharedKeys.v24023, maskMove90), (EN.Certificate.SharedKeys.v24068, maskMove72), (EN.Certificate.SharedKeys.v24024, maskMove91), (EN.Certificate.SharedKeys.v24069, maskMove74), (EN.Certificate.SharedKeys.v24104, maskMove92), (EN.Certificate.SharedKeys.v24123, maskMove76)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowMaskMovesOK pattern8 sizeOK8 1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨639, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-705499) 67108864, #[(⟨6, 639, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2551, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39423, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39934, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39935, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40574, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40958, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04661, maskMove14), (EN.Certificate.SharedKeys.v16494, maskMove93), (EN.Certificate.SharedKeys.v16652, maskMove47), (EN.Certificate.SharedKeys.v17827, maskMove78), (EN.Certificate.SharedKeys.v17899, maskMove48), (EN.Certificate.SharedKeys.v17835, maskMove94), (EN.Certificate.SharedKeys.v17906, maskMove51), (EN.Certificate.SharedKeys.v21596, maskMove80), (EN.Certificate.SharedKeys.v21613, maskMove52), (EN.Certificate.SharedKeys.v22410, maskMove95), (EN.Certificate.SharedKeys.v22458, maskMove55), (EN.Certificate.SharedKeys.v23084, maskMove82), (EN.Certificate.SharedKeys.v23135, maskMove56), (EN.Certificate.SharedKeys.v23093, maskMove96), (EN.Certificate.SharedKeys.v23144, maskMove59), (EN.Certificate.SharedKeys.v23428, maskMove84), (EN.Certificate.SharedKeys.v23462, maskMove60), (EN.Certificate.SharedKeys.v22410, maskMove97), (EN.Certificate.SharedKeys.v22458, maskMove63), (EN.Certificate.SharedKeys.v23084, maskMove86), (EN.Certificate.SharedKeys.v23135, maskMove64), (EN.Certificate.SharedKeys.v23093, maskMove98), (EN.Certificate.SharedKeys.v23144, maskMove67), (EN.Certificate.SharedKeys.v23428, maskMove88), (EN.Certificate.SharedKeys.v23462, maskMove68), (EN.Certificate.SharedKeys.v23849, maskMove99), (EN.Certificate.SharedKeys.v23891, maskMove71), (EN.Certificate.SharedKeys.v24023, maskMove90), (EN.Certificate.SharedKeys.v24068, maskMove72), (EN.Certificate.SharedKeys.v24031, maskMove100), (EN.Certificate.SharedKeys.v24076, maskMove75), (EN.Certificate.SharedKeys.v24104, maskMove92), (EN.Certificate.SharedKeys.v24123, maskMove76)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowMaskMovesOK pattern9 sizeOK9 2 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨639, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (6179) 1048576, #[(⟨6, 639, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 0, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2551, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39423, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39934, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39935, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40574, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40958, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04660, maskMove14), (EN.Certificate.SharedKeys.v16497, maskMove101), (EN.Certificate.SharedKeys.v16655, maskMove49), (EN.Certificate.SharedKeys.v17828, maskMove79), (EN.Certificate.SharedKeys.v17900, maskMove50), (EN.Certificate.SharedKeys.v17835, maskMove94), (EN.Certificate.SharedKeys.v17906, maskMove51), (EN.Certificate.SharedKeys.v21596, maskMove80), (EN.Certificate.SharedKeys.v21613, maskMove52), (EN.Certificate.SharedKeys.v22412, maskMove102), (EN.Certificate.SharedKeys.v22460, maskMove57), (EN.Certificate.SharedKeys.v23085, maskMove83), (EN.Certificate.SharedKeys.v23136, maskMove58), (EN.Certificate.SharedKeys.v23093, maskMove96), (EN.Certificate.SharedKeys.v23144, maskMove59), (EN.Certificate.SharedKeys.v23428, maskMove84), (EN.Certificate.SharedKeys.v23462, maskMove60), (EN.Certificate.SharedKeys.v22412, maskMove103), (EN.Certificate.SharedKeys.v22460, maskMove65), (EN.Certificate.SharedKeys.v23085, maskMove87), (EN.Certificate.SharedKeys.v23136, maskMove66), (EN.Certificate.SharedKeys.v23093, maskMove98), (EN.Certificate.SharedKeys.v23144, maskMove67), (EN.Certificate.SharedKeys.v23428, maskMove88), (EN.Certificate.SharedKeys.v23462, maskMove68), (EN.Certificate.SharedKeys.v23851, maskMove104), (EN.Certificate.SharedKeys.v23893, maskMove73), (EN.Certificate.SharedKeys.v24024, maskMove91), (EN.Certificate.SharedKeys.v24069, maskMove74), (EN.Certificate.SharedKeys.v24031, maskMove100), (EN.Certificate.SharedKeys.v24076, maskMove75), (EN.Certificate.SharedKeys.v24104, maskMove92), (EN.Certificate.SharedKeys.v24123, maskMove76)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowMaskMovesOK pattern10 sizeOK10 3 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨639, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-4925) 2097152, #[(⟨6, 639, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39471, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40511, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40958, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04659, maskMove105), (EN.Certificate.SharedKeys.v21676, maskMove106), (EN.Certificate.SharedKeys.v21743, maskMove53), (EN.Certificate.SharedKeys.v22402, maskMove81), (EN.Certificate.SharedKeys.v22450, maskMove54), (EN.Certificate.SharedKeys.v22410, maskMove95), (EN.Certificate.SharedKeys.v22458, maskMove55), (EN.Certificate.SharedKeys.v23084, maskMove82), (EN.Certificate.SharedKeys.v23135, maskMove56), (EN.Certificate.SharedKeys.v22412, maskMove102), (EN.Certificate.SharedKeys.v22460, maskMove57), (EN.Certificate.SharedKeys.v23085, maskMove83), (EN.Certificate.SharedKeys.v23136, maskMove58), (EN.Certificate.SharedKeys.v23093, maskMove96), (EN.Certificate.SharedKeys.v23144, maskMove59), (EN.Certificate.SharedKeys.v23428, maskMove84), (EN.Certificate.SharedKeys.v23462, maskMove60), (EN.Certificate.SharedKeys.v23578, maskMove107), (EN.Certificate.SharedKeys.v23599, maskMove69), (EN.Certificate.SharedKeys.v23842, maskMove89), (EN.Certificate.SharedKeys.v23884, maskMove70), (EN.Certificate.SharedKeys.v23849, maskMove99), (EN.Certificate.SharedKeys.v23891, maskMove71), (EN.Certificate.SharedKeys.v24023, maskMove90), (EN.Certificate.SharedKeys.v24068, maskMove72), (EN.Certificate.SharedKeys.v23851, maskMove104), (EN.Certificate.SharedKeys.v23893, maskMove73), (EN.Certificate.SharedKeys.v24024, maskMove91), (EN.Certificate.SharedKeys.v24069, maskMove74), (EN.Certificate.SharedKeys.v24031, maskMove100), (EN.Certificate.SharedKeys.v24076, maskMove75), (EN.Certificate.SharedKeys.v24104, maskMove92), (EN.Certificate.SharedKeys.v24123, maskMove76)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowMaskMovesOK pattern11 sizeOK11 4 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-4925) 2097152, #[(⟨6, 639, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39471, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40511, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40958, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  replayPatternAt 2 ⟨63, (0, 1), (2, 3), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-24895) 16777216, #[(⟨4, 63, 0, 5, #[0, 0, 0, 2]⟩, 1), (⟨4, 63, 0, 5, #[0, 0, 0, 3]⟩, -1), (⟨5, 191, 0, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 5, #[0, 2, 0, 0, 0]⟩, -2), (⟨5, 511, 0, 7, #[0, 2, 0, 0, 0]⟩, -2), (⟨5, 511, 0, 7, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 1023, 0, 7, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00720, maskMove0), (EN.Certificate.SharedKeys.v02360, maskMove108), (EN.Certificate.SharedKeys.v03420, maskMove10), (EN.Certificate.SharedKeys.v03420, maskMove5), (EN.Certificate.SharedKeys.v03695, maskMove6), (EN.Certificate.SharedKeys.v03333, maskMove11), (EN.Certificate.SharedKeys.v03700, maskMove109), (EN.Certificate.SharedKeys.v03700, maskMove110), (EN.Certificate.SharedKeys.v03784, maskMove8)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowMaskMovesOK pattern13 sizeOK13 3 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 2 ⟨63, (0, 1), (2, 3), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-705791) 16777216, #[(⟨4, 63, 0, 5, #[0, 0, 0, 2]⟩, 1), (⟨4, 63, 0, 5, #[0, 0, 1, 2]⟩, -1), (⟨5, 191, 0, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 5, #[0, 0, 0, 2, 0]⟩, -2), (⟨5, 511, 0, 7, #[0, 2, 0, 0, 0]⟩, -2), (⟨5, 511, 0, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 1023, 0, 7, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00722, maskMove0), (EN.Certificate.SharedKeys.v02355, maskMove111), (EN.Certificate.SharedKeys.v03414, maskMove112), (EN.Certificate.SharedKeys.v03414, maskMove3), (EN.Certificate.SharedKeys.v03691, maskMove4), (EN.Certificate.SharedKeys.v03333, maskMove11), (EN.Certificate.SharedKeys.v03700, maskMove109), (EN.Certificate.SharedKeys.v03700, maskMove110), (EN.Certificate.SharedKeys.v03784, maskMove8)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowMaskMovesOK pattern14 sizeOK14 2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 2 ⟨63, (0, 1), (2, 3), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (234045) 16777216, #[(⟨4, 63, 0, 5, #[0, 0, 0, 2]⟩, 1), (⟨4, 63, 0, 5, #[0, 1, 0, 2]⟩, -1), (⟨5, 191, 0, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 255, 1, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 511, 0, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 511, 0, 7, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 511, 0, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 1023, 0, 7, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00724, maskMove113), (EN.Certificate.SharedKeys.v02350, maskMove13), (EN.Certificate.SharedKeys.v03328, maskMove2), (EN.Certificate.SharedKeys.v03414, maskMove112), (EN.Certificate.SharedKeys.v03691, maskMove4), (EN.Certificate.SharedKeys.v03420, maskMove10), (EN.Certificate.SharedKeys.v03695, maskMove6), (EN.Certificate.SharedKeys.v03700, maskMove109), (EN.Certificate.SharedKeys.v03784, maskMove8)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowMaskMovesOK pattern15 sizeOK15 0 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 0 row15
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK15)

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

end EN.Certificate.ReplayDegreeRows.Rows03712
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03728

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 3
  source := 191
  destination := 191
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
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
  source := 447
  destination := 255
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 3
  source := 511
  destination := 511
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 3
  source := 703
  destination := 255
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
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
  source := 959
  destination := 511
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 3
  source := 1023
  destination := 1023
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 4
  source := 639
  destination := 639
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 895
  destination := 767
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 2687
  destination := 767
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 2943
  destination := 1791
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 4
  source := 8831
  destination := 767
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 9087
  destination := 1791
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 4
  source := 10879
  destination := 1791
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 11135
  destination := 5887
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 4
  source := 17023
  destination := 5919
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 17279
  destination := 5951
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 19071
  destination := 5951
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 19327
  destination := 6015
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 25215
  destination := 5951
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 25471
  destination := 6015
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 27263
  destination := 6015
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 27519
  destination := 6143
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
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
  source := 2927
  destination := 1783
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 9071
  destination := 1783
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 11119
  destination := 5879
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 17263
  destination := 5950
  witness := ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 19311
  destination := 6014
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 4
  source := 25455
  destination := 6014
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 4
  source := 27503
  destination := 6142
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 3
  source := 191
  destination := 191
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 4
  source := 2671
  destination := 759
  witness := ⟨#[1, 3, 0, 2, 4, 5], #[2, 0, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 4
  source := 10863
  destination := 1783
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 4
  source := 19055
  destination := 5950
  witness := ⟨#[2, 4, 0, 3, 1, 5], #[2, 4, 0, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 4
  source := 27247
  destination := 6014
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 4
  source := 17007
  destination := 5873
  witness := ⟨#[1, 2, 3, 4, 0, 5], #[4, 0, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 4
  source := 25199
  destination := 5950
  witness := ⟨#[2, 4, 3, 0, 1, 5], #[3, 4, 0, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 2303
  destination := 2303
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 3327
  destination := 2559
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 18687
  destination := 2559
  witness := ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 19711
  destination := 6655
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 133375
  destination := 2559
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 134399
  destination := 6655
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 149759
  destination := 6655
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 150783
  destination := 39423
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 526591
  destination := 39487
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 527615
  destination := 39551
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 542975
  destination := 39551
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 543999
  destination := 39679
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 657663
  destination := 39551
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 658687
  destination := 39679
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 674047
  destination := 39679
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 675071
  destination := 39935
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1050879
  destination := 39487
  witness := ⟨#[0, 2, 3, 4, 6, 1, 5], #[0, 5, 1, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1051903
  destination := 39551
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1067263
  destination := 39551
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1068287
  destination := 39679
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1181951
  destination := 39551
  witness := ⟨#[0, 3, 4, 2, 6, 5, 1], #[0, 6, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1182975
  destination := 39679
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1198335
  destination := 39679
  witness := ⟨#[0, 4, 2, 3, 6, 5, 1], #[0, 6, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1199359
  destination := 39935
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 1575167
  destination := 40511
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 1576191
  destination := 40575
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 1591551
  destination := 40575
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 1592575
  destination := 40703
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 1706239
  destination := 40575
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 1707263
  destination := 40703
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1722623
  destination := 40703
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1723647
  destination := 40959
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 3295
  destination := 2551
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 19679
  destination := 6647
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 134367
  destination := 6647
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 150751
  destination := 39415
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 527583
  destination := 39550
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 543967
  destination := 39678
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 658655
  destination := 39678
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 675039
  destination := 39934
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1051871
  destination := 39550
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 1068255
  destination := 39678
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 1182943
  destination := 39678
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 1199327
  destination := 39934
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 1576159
  destination := 40574
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1592543
  destination := 40702
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 1707231
  destination := 40702
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1723615
  destination := 40958
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 639
  destination := 639
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 18655
  destination := 2551
  witness := ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 149727
  destination := 6647
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 542943
  destination := 39550
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 674015
  destination := 39678
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 1067231
  destination := 39550
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 1198303
  destination := 39678
  witness := ⟨#[0, 4, 2, 3, 6, 5, 1], #[0, 6, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 1591519
  destination := 40574
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 1722591
  destination := 40702
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 639
  destination := 639
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 526559
  destination := 39471
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 657631
  destination := 39550
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 1575135
  destination := 40510
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 5
  source := 1706207
  destination := 40574
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 3
  source := 191
  destination := 191
  witness := ⟨#[0, 3, 2, 1, 4], #[0, 3, 2, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 4
  source := 879
  destination := 759
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 4
  source := 17263
  destination := 5950
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 2 ⟨63, (0, 1), (2, 3), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (234045) 16777216, #[(⟨4, 63, 0, 5, #[0, 0, 0, 2]⟩, 1), (⟨4, 63, 0, 5, #[0, 1, 0, 2]⟩, -1), (⟨5, 191, 0, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 255, 1, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 511, 0, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 511, 0, 7, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 511, 0, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 1023, 0, 7, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00724, maskMove0), (EN.Certificate.SharedKeys.v02350, maskMove1), (EN.Certificate.SharedKeys.v03328, maskMove2), (EN.Certificate.SharedKeys.v03414, maskMove3), (EN.Certificate.SharedKeys.v03691, maskMove4), (EN.Certificate.SharedKeys.v03420, maskMove5), (EN.Certificate.SharedKeys.v03695, maskMove6), (EN.Certificate.SharedKeys.v03700, maskMove7), (EN.Certificate.SharedKeys.v03784, maskMove8)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowMaskMovesOK pattern0 sizeOK0 0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-46657) 4194304, #[(⟨5, 191, 0, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1791, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1791, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02360, maskMove1), (EN.Certificate.SharedKeys.v04668, maskMove9), (EN.Certificate.SharedKeys.v06854, maskMove10), (EN.Certificate.SharedKeys.v06895, maskMove11), (EN.Certificate.SharedKeys.v09401, maskMove12), (EN.Certificate.SharedKeys.v06895, maskMove13), (EN.Certificate.SharedKeys.v09401, maskMove14), (EN.Certificate.SharedKeys.v09424, maskMove15), (EN.Certificate.SharedKeys.v12261, maskMove16), (EN.Certificate.SharedKeys.v12496, maskMove17), (EN.Certificate.SharedKeys.v13232, maskMove18), (EN.Certificate.SharedKeys.v13280, maskMove19), (EN.Certificate.SharedKeys.v14170, maskMove20), (EN.Certificate.SharedKeys.v13280, maskMove21), (EN.Certificate.SharedKeys.v14170, maskMove22), (EN.Certificate.SharedKeys.v14201, maskMove23), (EN.Certificate.SharedKeys.v14465, maskMove24)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowMaskMovesOK pattern1 sizeOK1 0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-244339) 16777216, #[(⟨5, 191, 0, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 759, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1791, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5879, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6142, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02359, maskMove1), (EN.Certificate.SharedKeys.v05904, maskMove25), (EN.Certificate.SharedKeys.v06854, maskMove10), (EN.Certificate.SharedKeys.v08962, maskMove26), (EN.Certificate.SharedKeys.v09401, maskMove12), (EN.Certificate.SharedKeys.v08962, maskMove27), (EN.Certificate.SharedKeys.v09401, maskMove14), (EN.Certificate.SharedKeys.v12173, maskMove28), (EN.Certificate.SharedKeys.v12261, maskMove16), (EN.Certificate.SharedKeys.v13054, maskMove29), (EN.Certificate.SharedKeys.v13232, maskMove18), (EN.Certificate.SharedKeys.v13894, maskMove30), (EN.Certificate.SharedKeys.v14170, maskMove20), (EN.Certificate.SharedKeys.v13894, maskMove31), (EN.Certificate.SharedKeys.v14170, maskMove22), (EN.Certificate.SharedKeys.v14373, maskMove32), (EN.Certificate.SharedKeys.v14465, maskMove24)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowMaskMovesOK pattern2 sizeOK2 1 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-436211) 33554432, #[(⟨5, 191, 0, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 759, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02358, maskMove33), (EN.Certificate.SharedKeys.v05933, maskMove34), (EN.Certificate.SharedKeys.v06895, maskMove11), (EN.Certificate.SharedKeys.v08962, maskMove26), (EN.Certificate.SharedKeys.v09401, maskMove12), (EN.Certificate.SharedKeys.v08987, maskMove35), (EN.Certificate.SharedKeys.v09424, maskMove15), (EN.Certificate.SharedKeys.v12173, maskMove28), (EN.Certificate.SharedKeys.v12261, maskMove16), (EN.Certificate.SharedKeys.v13097, maskMove36), (EN.Certificate.SharedKeys.v13280, maskMove19), (EN.Certificate.SharedKeys.v13894, maskMove30), (EN.Certificate.SharedKeys.v14170, maskMove20), (EN.Certificate.SharedKeys.v13925, maskMove37), (EN.Certificate.SharedKeys.v14201, maskMove23), (EN.Certificate.SharedKeys.v14373, maskMove32), (EN.Certificate.SharedKeys.v14465, maskMove24)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowMaskMovesOK pattern3 sizeOK3 2 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-436211) 33554432, #[(⟨5, 191, 0, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 759, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-375567) 67108864, #[(⟨5, 191, 0, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 0, 7, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 5873, 5, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 5951, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02357, maskMove1), (EN.Certificate.SharedKeys.v12005, maskMove38), (EN.Certificate.SharedKeys.v12496, maskMove17), (EN.Certificate.SharedKeys.v13054, maskMove29), (EN.Certificate.SharedKeys.v13232, maskMove18), (EN.Certificate.SharedKeys.v13097, maskMove36), (EN.Certificate.SharedKeys.v13280, maskMove19), (EN.Certificate.SharedKeys.v13894, maskMove30), (EN.Certificate.SharedKeys.v14170, maskMove20), (EN.Certificate.SharedKeys.v13097, maskMove39), (EN.Certificate.SharedKeys.v13280, maskMove21), (EN.Certificate.SharedKeys.v13894, maskMove31), (EN.Certificate.SharedKeys.v14170, maskMove22), (EN.Certificate.SharedKeys.v13925, maskMove37), (EN.Certificate.SharedKeys.v14201, maskMove23), (EN.Certificate.SharedKeys.v14373, maskMove32), (EN.Certificate.SharedKeys.v14465, maskMove24)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowMaskMovesOK pattern5 sizeOK5 4 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨639, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-121751) 67108864, #[(⟨6, 639, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2303, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6655, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6655, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39423, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39679, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39679, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39935, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40511, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40703, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40703, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04668, maskMove9), (EN.Certificate.SharedKeys.v16170, maskMove40), (EN.Certificate.SharedKeys.v16647, maskMove41), (EN.Certificate.SharedKeys.v16653, maskMove42), (EN.Certificate.SharedKeys.v17901, maskMove43), (EN.Certificate.SharedKeys.v16653, maskMove44), (EN.Certificate.SharedKeys.v17901, maskMove45), (EN.Certificate.SharedKeys.v17905, maskMove46), (EN.Certificate.SharedKeys.v21614, maskMove47), (EN.Certificate.SharedKeys.v21744, maskMove48), (EN.Certificate.SharedKeys.v22451, maskMove49), (EN.Certificate.SharedKeys.v22459, maskMove50), (EN.Certificate.SharedKeys.v23137, maskMove51), (EN.Certificate.SharedKeys.v22459, maskMove52), (EN.Certificate.SharedKeys.v23137, maskMove53), (EN.Certificate.SharedKeys.v23143, maskMove54), (EN.Certificate.SharedKeys.v23463, maskMove55), (EN.Certificate.SharedKeys.v21744, maskMove56), (EN.Certificate.SharedKeys.v22451, maskMove57), (EN.Certificate.SharedKeys.v22459, maskMove58), (EN.Certificate.SharedKeys.v23137, maskMove59), (EN.Certificate.SharedKeys.v22459, maskMove60), (EN.Certificate.SharedKeys.v23137, maskMove61), (EN.Certificate.SharedKeys.v23143, maskMove62), (EN.Certificate.SharedKeys.v23463, maskMove63), (EN.Certificate.SharedKeys.v23600, maskMove64), (EN.Certificate.SharedKeys.v23885, maskMove65), (EN.Certificate.SharedKeys.v23892, maskMove66), (EN.Certificate.SharedKeys.v24070, maskMove67), (EN.Certificate.SharedKeys.v23892, maskMove68), (EN.Certificate.SharedKeys.v24070, maskMove69), (EN.Certificate.SharedKeys.v24075, maskMove70), (EN.Certificate.SharedKeys.v24124, maskMove71)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowMaskMovesOK pattern6 sizeOK6 0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨639, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (35917) 33554432, #[(⟨6, 639, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2551, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6655, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39415, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39423, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39679, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39934, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39935, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40574, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40703, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40958, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04667, maskMove9), (EN.Certificate.SharedKeys.v16490, maskMove72), (EN.Certificate.SharedKeys.v16647, maskMove41), (EN.Certificate.SharedKeys.v17830, maskMove73), (EN.Certificate.SharedKeys.v17901, maskMove43), (EN.Certificate.SharedKeys.v17830, maskMove74), (EN.Certificate.SharedKeys.v17901, maskMove45), (EN.Certificate.SharedKeys.v21598, maskMove75), (EN.Certificate.SharedKeys.v21614, maskMove47), (EN.Certificate.SharedKeys.v22403, maskMove76), (EN.Certificate.SharedKeys.v22451, maskMove49), (EN.Certificate.SharedKeys.v23086, maskMove77), (EN.Certificate.SharedKeys.v23137, maskMove51), (EN.Certificate.SharedKeys.v23086, maskMove78), (EN.Certificate.SharedKeys.v23137, maskMove53), (EN.Certificate.SharedKeys.v23429, maskMove79), (EN.Certificate.SharedKeys.v23463, maskMove55), (EN.Certificate.SharedKeys.v22403, maskMove80), (EN.Certificate.SharedKeys.v22451, maskMove57), (EN.Certificate.SharedKeys.v23086, maskMove81), (EN.Certificate.SharedKeys.v23137, maskMove59), (EN.Certificate.SharedKeys.v23086, maskMove82), (EN.Certificate.SharedKeys.v23137, maskMove61), (EN.Certificate.SharedKeys.v23429, maskMove83), (EN.Certificate.SharedKeys.v23463, maskMove63), (EN.Certificate.SharedKeys.v23843, maskMove84), (EN.Certificate.SharedKeys.v23885, maskMove65), (EN.Certificate.SharedKeys.v24025, maskMove85), (EN.Certificate.SharedKeys.v24070, maskMove67), (EN.Certificate.SharedKeys.v24025, maskMove86), (EN.Certificate.SharedKeys.v24070, maskMove69), (EN.Certificate.SharedKeys.v24105, maskMove87), (EN.Certificate.SharedKeys.v24124, maskMove71)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowMaskMovesOK pattern7 sizeOK7 1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨639, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-7143) 8388608, #[(⟨6, 639, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2551, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39423, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39934, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39935, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40574, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40958, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04666, maskMove88), (EN.Certificate.SharedKeys.v16495, maskMove89), (EN.Certificate.SharedKeys.v16653, maskMove42), (EN.Certificate.SharedKeys.v17830, maskMove73), (EN.Certificate.SharedKeys.v17901, maskMove43), (EN.Certificate.SharedKeys.v17834, maskMove90), (EN.Certificate.SharedKeys.v17905, maskMove46), (EN.Certificate.SharedKeys.v21598, maskMove75), (EN.Certificate.SharedKeys.v21614, maskMove47), (EN.Certificate.SharedKeys.v22411, maskMove91), (EN.Certificate.SharedKeys.v22459, maskMove50), (EN.Certificate.SharedKeys.v23086, maskMove77), (EN.Certificate.SharedKeys.v23137, maskMove51), (EN.Certificate.SharedKeys.v23092, maskMove92), (EN.Certificate.SharedKeys.v23143, maskMove54), (EN.Certificate.SharedKeys.v23429, maskMove79), (EN.Certificate.SharedKeys.v23463, maskMove55), (EN.Certificate.SharedKeys.v22411, maskMove93), (EN.Certificate.SharedKeys.v22459, maskMove58), (EN.Certificate.SharedKeys.v23086, maskMove81), (EN.Certificate.SharedKeys.v23137, maskMove59), (EN.Certificate.SharedKeys.v23092, maskMove94), (EN.Certificate.SharedKeys.v23143, maskMove62), (EN.Certificate.SharedKeys.v23429, maskMove83), (EN.Certificate.SharedKeys.v23463, maskMove63), (EN.Certificate.SharedKeys.v23850, maskMove95), (EN.Certificate.SharedKeys.v23892, maskMove66), (EN.Certificate.SharedKeys.v24025, maskMove85), (EN.Certificate.SharedKeys.v24070, maskMove67), (EN.Certificate.SharedKeys.v24030, maskMove96), (EN.Certificate.SharedKeys.v24075, maskMove70), (EN.Certificate.SharedKeys.v24105, maskMove87), (EN.Certificate.SharedKeys.v24124, maskMove71)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowMaskMovesOK pattern8 sizeOK8 2 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-7143) 8388608, #[(⟨6, 639, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2551, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39423, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39934, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39935, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40574, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40958, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨639, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-111543) 16777216, #[(⟨6, 639, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39471, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40511, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40575, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40702, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40703, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40702, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40958, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04665, maskMove97), (EN.Certificate.SharedKeys.v21677, maskMove98), (EN.Certificate.SharedKeys.v21744, maskMove48), (EN.Certificate.SharedKeys.v22403, maskMove76), (EN.Certificate.SharedKeys.v22451, maskMove49), (EN.Certificate.SharedKeys.v22411, maskMove91), (EN.Certificate.SharedKeys.v22459, maskMove50), (EN.Certificate.SharedKeys.v23086, maskMove77), (EN.Certificate.SharedKeys.v23137, maskMove51), (EN.Certificate.SharedKeys.v22411, maskMove99), (EN.Certificate.SharedKeys.v22459, maskMove52), (EN.Certificate.SharedKeys.v23086, maskMove78), (EN.Certificate.SharedKeys.v23137, maskMove53), (EN.Certificate.SharedKeys.v23092, maskMove92), (EN.Certificate.SharedKeys.v23143, maskMove54), (EN.Certificate.SharedKeys.v23429, maskMove79), (EN.Certificate.SharedKeys.v23463, maskMove55), (EN.Certificate.SharedKeys.v23579, maskMove100), (EN.Certificate.SharedKeys.v23600, maskMove64), (EN.Certificate.SharedKeys.v23843, maskMove84), (EN.Certificate.SharedKeys.v23885, maskMove65), (EN.Certificate.SharedKeys.v23850, maskMove95), (EN.Certificate.SharedKeys.v23892, maskMove66), (EN.Certificate.SharedKeys.v24025, maskMove85), (EN.Certificate.SharedKeys.v24070, maskMove67), (EN.Certificate.SharedKeys.v23850, maskMove101), (EN.Certificate.SharedKeys.v23892, maskMove68), (EN.Certificate.SharedKeys.v24025, maskMove86), (EN.Certificate.SharedKeys.v24070, maskMove69), (EN.Certificate.SharedKeys.v24030, maskMove96), (EN.Certificate.SharedKeys.v24075, maskMove70), (EN.Certificate.SharedKeys.v24105, maskMove87), (EN.Certificate.SharedKeys.v24124, maskMove71)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowMaskMovesOK pattern10 sizeOK10 4 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-111543) 16777216, #[(⟨6, 639, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39471, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40511, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40575, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40702, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40703, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40702, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40958, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-2705313) 67108864, #[(⟨5, 191, 3, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 1791, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 5887, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 6015, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 6143, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02371, maskMove1), (EN.Certificate.SharedKeys.v04673, maskMove9), (EN.Certificate.SharedKeys.v06946, maskMove10), (EN.Certificate.SharedKeys.v06946, maskMove11), (EN.Certificate.SharedKeys.v09443, maskMove12), (EN.Certificate.SharedKeys.v06946, maskMove13), (EN.Certificate.SharedKeys.v09443, maskMove14), (EN.Certificate.SharedKeys.v09443, maskMove15), (EN.Certificate.SharedKeys.v12265, maskMove16), (EN.Certificate.SharedKeys.v12449, maskMove17), (EN.Certificate.SharedKeys.v13293, maskMove18), (EN.Certificate.SharedKeys.v13293, maskMove19), (EN.Certificate.SharedKeys.v14214, maskMove20), (EN.Certificate.SharedKeys.v13293, maskMove21), (EN.Certificate.SharedKeys.v14214, maskMove22), (EN.Certificate.SharedKeys.v14214, maskMove23), (EN.Certificate.SharedKeys.v14470, maskMove24)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowMaskMovesOK pattern12 sizeOK12 0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-400439) 33554432, #[(⟨5, 191, 3, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 759, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1791, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5879, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6142, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02370, maskMove102), (EN.Certificate.SharedKeys.v05953, maskMove103), (EN.Certificate.SharedKeys.v06946, maskMove10), (EN.Certificate.SharedKeys.v09007, maskMove26), (EN.Certificate.SharedKeys.v09443, maskMove12), (EN.Certificate.SharedKeys.v09007, maskMove27), (EN.Certificate.SharedKeys.v09443, maskMove14), (EN.Certificate.SharedKeys.v12185, maskMove28), (EN.Certificate.SharedKeys.v12265, maskMove16), (EN.Certificate.SharedKeys.v13110, maskMove104), (EN.Certificate.SharedKeys.v13293, maskMove18), (EN.Certificate.SharedKeys.v13938, maskMove30), (EN.Certificate.SharedKeys.v14214, maskMove20), (EN.Certificate.SharedKeys.v13938, maskMove31), (EN.Certificate.SharedKeys.v14214, maskMove22), (EN.Certificate.SharedKeys.v14378, maskMove32), (EN.Certificate.SharedKeys.v14470, maskMove24)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowMaskMovesOK pattern13 sizeOK13 1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-400439) 33554432, #[(⟨5, 191, 3, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 759, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1791, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5879, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6142, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def row15 : WeightedRow := ⟨mkRat (-400439) 33554432, #[(⟨5, 191, 3, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 759, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1791, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5879, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6142, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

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

end EN.Certificate.ReplayDegreeRows.Rows03728
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03744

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
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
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
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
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
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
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
  witness := ⟨#[0, 3, 2, 1, 4, 5], #[0, 3, 2, 1, 4, 5]⟩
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
  source := 526559
  destination := 39471
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 542943
  destination := 39550
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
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
  source := 1575135
  destination := 40510
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1591519
  destination := 40574
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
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
  level := 5
  source := 1050847
  destination := 39471
  witness := ⟨#[0, 2, 3, 4, 6, 1, 5], #[0, 5, 1, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1067231
  destination := 39550
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1181919
  destination := 39550
  witness := ⟨#[0, 3, 4, 2, 6, 5, 1], #[0, 6, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1198303
  destination := 39678
  witness := ⟨#[0, 4, 2, 3, 6, 5, 1], #[0, 6, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 639
  destination := 639
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 895
  destination := 767
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 2687
  destination := 767
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 2943
  destination := 1791
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 8831
  destination := 767
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 9087
  destination := 1791
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 10879
  destination := 1791
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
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
  level := 3
  source := 191
  destination := 191
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 879
  destination := 759
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 2927
  destination := 1783
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 9071
  destination := 1783
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 11119
  destination := 5879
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

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-1015245) 67108864, #[(⟨5, 191, 3, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 5873, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 5951, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 6014, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 6015, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -3), (⟨6, 6142, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02369, maskMove0), (EN.Certificate.SharedKeys.v11946, maskMove1), (EN.Certificate.SharedKeys.v12449, maskMove2), (EN.Certificate.SharedKeys.v13110, maskMove3), (EN.Certificate.SharedKeys.v13293, maskMove4), (EN.Certificate.SharedKeys.v13110, maskMove5), (EN.Certificate.SharedKeys.v13293, maskMove6), (EN.Certificate.SharedKeys.v13938, maskMove7), (EN.Certificate.SharedKeys.v14214, maskMove8), (EN.Certificate.SharedKeys.v13110, maskMove9), (EN.Certificate.SharedKeys.v13293, maskMove10), (EN.Certificate.SharedKeys.v13938, maskMove11), (EN.Certificate.SharedKeys.v14214, maskMove12), (EN.Certificate.SharedKeys.v13938, maskMove13), (EN.Certificate.SharedKeys.v14214, maskMove14), (EN.Certificate.SharedKeys.v14378, maskMove15), (EN.Certificate.SharedKeys.v14470, maskMove16)]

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
  replayPatternAt 4 ⟨639, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-4579387) 67108864, #[(⟨6, 639, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2303, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 6655, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 39423, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 39679, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 39935, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 39679, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 39935, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40511, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 40703, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 40959, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04673, maskMove17), (EN.Certificate.SharedKeys.v16171, maskMove18), (EN.Certificate.SharedKeys.v16661, maskMove19), (EN.Certificate.SharedKeys.v16661, maskMove20), (EN.Certificate.SharedKeys.v17908, maskMove21), (EN.Certificate.SharedKeys.v16661, maskMove22), (EN.Certificate.SharedKeys.v17908, maskMove23), (EN.Certificate.SharedKeys.v17908, maskMove24), (EN.Certificate.SharedKeys.v21615, maskMove25), (EN.Certificate.SharedKeys.v21733, maskMove26), (EN.Certificate.SharedKeys.v22461, maskMove27), (EN.Certificate.SharedKeys.v22461, maskMove28), (EN.Certificate.SharedKeys.v23145, maskMove29), (EN.Certificate.SharedKeys.v22461, maskMove30), (EN.Certificate.SharedKeys.v23145, maskMove31), (EN.Certificate.SharedKeys.v23145, maskMove32), (EN.Certificate.SharedKeys.v23464, maskMove33), (EN.Certificate.SharedKeys.v21745, maskMove34), (EN.Certificate.SharedKeys.v22467, maskMove35), (EN.Certificate.SharedKeys.v22467, maskMove36), (EN.Certificate.SharedKeys.v23151, maskMove37), (EN.Certificate.SharedKeys.v22467, maskMove38), (EN.Certificate.SharedKeys.v23151, maskMove39), (EN.Certificate.SharedKeys.v23151, maskMove40), (EN.Certificate.SharedKeys.v23469, maskMove41), (EN.Certificate.SharedKeys.v23601, maskMove42), (EN.Certificate.SharedKeys.v23894, maskMove43), (EN.Certificate.SharedKeys.v23894, maskMove44), (EN.Certificate.SharedKeys.v24077, maskMove45), (EN.Certificate.SharedKeys.v23894, maskMove46), (EN.Certificate.SharedKeys.v24077, maskMove47), (EN.Certificate.SharedKeys.v24077, maskMove48), (EN.Certificate.SharedKeys.v24125, maskMove49)]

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
  replayPatternAt 4 ⟨639, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (203019) 33554432, #[(⟨6, 639, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2551, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6655, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39415, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39423, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39934, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39934, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40703, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40958, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04672, maskMove50), (EN.Certificate.SharedKeys.v16498, maskMove51), (EN.Certificate.SharedKeys.v16661, maskMove19), (EN.Certificate.SharedKeys.v17837, maskMove52), (EN.Certificate.SharedKeys.v17908, maskMove21), (EN.Certificate.SharedKeys.v17837, maskMove53), (EN.Certificate.SharedKeys.v17908, maskMove23), (EN.Certificate.SharedKeys.v21600, maskMove54), (EN.Certificate.SharedKeys.v21615, maskMove25), (EN.Certificate.SharedKeys.v22413, maskMove55), (EN.Certificate.SharedKeys.v22461, maskMove27), (EN.Certificate.SharedKeys.v23094, maskMove56), (EN.Certificate.SharedKeys.v23145, maskMove29), (EN.Certificate.SharedKeys.v23094, maskMove57), (EN.Certificate.SharedKeys.v23145, maskMove31), (EN.Certificate.SharedKeys.v23430, maskMove58), (EN.Certificate.SharedKeys.v23464, maskMove33), (EN.Certificate.SharedKeys.v22419, maskMove59), (EN.Certificate.SharedKeys.v22467, maskMove35), (EN.Certificate.SharedKeys.v23100, maskMove60), (EN.Certificate.SharedKeys.v23151, maskMove37), (EN.Certificate.SharedKeys.v23100, maskMove61), (EN.Certificate.SharedKeys.v23151, maskMove39), (EN.Certificate.SharedKeys.v23435, maskMove62), (EN.Certificate.SharedKeys.v23469, maskMove41), (EN.Certificate.SharedKeys.v23852, maskMove63), (EN.Certificate.SharedKeys.v23894, maskMove43), (EN.Certificate.SharedKeys.v24032, maskMove64), (EN.Certificate.SharedKeys.v24077, maskMove45), (EN.Certificate.SharedKeys.v24032, maskMove65), (EN.Certificate.SharedKeys.v24077, maskMove47), (EN.Certificate.SharedKeys.v24106, maskMove66), (EN.Certificate.SharedKeys.v24125, maskMove49)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex1 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (203019) 33554432, #[(⟨6, 639, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2551, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6655, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39415, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39423, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39934, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39934, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40703, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40958, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def row4 : WeightedRow := ⟨mkRat (203019) 33554432, #[(⟨6, 639, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2551, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6655, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39415, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39423, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39934, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39934, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40703, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40958, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨639, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-706177) 67108864, #[(⟨6, 639, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39471, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 39551, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 39678, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 39679, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 39934, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40511, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 40575, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 40702, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 40703, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 40958, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04671, maskMove17), (EN.Certificate.SharedKeys.v21667, maskMove67), (EN.Certificate.SharedKeys.v21733, maskMove26), (EN.Certificate.SharedKeys.v22413, maskMove55), (EN.Certificate.SharedKeys.v22461, maskMove27), (EN.Certificate.SharedKeys.v22413, maskMove68), (EN.Certificate.SharedKeys.v22461, maskMove28), (EN.Certificate.SharedKeys.v23094, maskMove56), (EN.Certificate.SharedKeys.v23145, maskMove29), (EN.Certificate.SharedKeys.v22413, maskMove69), (EN.Certificate.SharedKeys.v22461, maskMove30), (EN.Certificate.SharedKeys.v23094, maskMove57), (EN.Certificate.SharedKeys.v23145, maskMove31), (EN.Certificate.SharedKeys.v23094, maskMove70), (EN.Certificate.SharedKeys.v23145, maskMove32), (EN.Certificate.SharedKeys.v23430, maskMove58), (EN.Certificate.SharedKeys.v23464, maskMove33), (EN.Certificate.SharedKeys.v23580, maskMove71), (EN.Certificate.SharedKeys.v23601, maskMove42), (EN.Certificate.SharedKeys.v23852, maskMove63), (EN.Certificate.SharedKeys.v23894, maskMove43), (EN.Certificate.SharedKeys.v23852, maskMove72), (EN.Certificate.SharedKeys.v23894, maskMove44), (EN.Certificate.SharedKeys.v24032, maskMove64), (EN.Certificate.SharedKeys.v24077, maskMove45), (EN.Certificate.SharedKeys.v23852, maskMove73), (EN.Certificate.SharedKeys.v23894, maskMove46), (EN.Certificate.SharedKeys.v24032, maskMove65), (EN.Certificate.SharedKeys.v24077, maskMove47), (EN.Certificate.SharedKeys.v24032, maskMove74), (EN.Certificate.SharedKeys.v24077, maskMove48), (EN.Certificate.SharedKeys.v24106, maskMove66), (EN.Certificate.SharedKeys.v24125, maskMove49)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex4 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨639, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-954477) 16777216, #[(⟨6, 639, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39471, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 39551, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 39678, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 39679, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 39934, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40511, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 40575, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 40702, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 40703, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 40958, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04670, maskMove17), (EN.Certificate.SharedKeys.v21678, maskMove75), (EN.Certificate.SharedKeys.v21745, maskMove34), (EN.Certificate.SharedKeys.v22419, maskMove59), (EN.Certificate.SharedKeys.v22467, maskMove35), (EN.Certificate.SharedKeys.v22419, maskMove76), (EN.Certificate.SharedKeys.v22467, maskMove36), (EN.Certificate.SharedKeys.v23100, maskMove60), (EN.Certificate.SharedKeys.v23151, maskMove37), (EN.Certificate.SharedKeys.v22419, maskMove77), (EN.Certificate.SharedKeys.v22467, maskMove38), (EN.Certificate.SharedKeys.v23100, maskMove61), (EN.Certificate.SharedKeys.v23151, maskMove39), (EN.Certificate.SharedKeys.v23100, maskMove78), (EN.Certificate.SharedKeys.v23151, maskMove40), (EN.Certificate.SharedKeys.v23435, maskMove62), (EN.Certificate.SharedKeys.v23469, maskMove41), (EN.Certificate.SharedKeys.v23580, maskMove71), (EN.Certificate.SharedKeys.v23601, maskMove42), (EN.Certificate.SharedKeys.v23852, maskMove63), (EN.Certificate.SharedKeys.v23894, maskMove43), (EN.Certificate.SharedKeys.v23852, maskMove72), (EN.Certificate.SharedKeys.v23894, maskMove44), (EN.Certificate.SharedKeys.v24032, maskMove64), (EN.Certificate.SharedKeys.v24077, maskMove45), (EN.Certificate.SharedKeys.v23852, maskMove73), (EN.Certificate.SharedKeys.v23894, maskMove46), (EN.Certificate.SharedKeys.v24032, maskMove65), (EN.Certificate.SharedKeys.v24077, maskMove47), (EN.Certificate.SharedKeys.v24032, maskMove74), (EN.Certificate.SharedKeys.v24077, maskMove48), (EN.Certificate.SharedKeys.v24106, maskMove66), (EN.Certificate.SharedKeys.v24125, maskMove49)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex5 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨639, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-907137) 67108864, #[(⟨6, 639, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2303, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 6655, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 39423, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 39679, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 39935, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40511, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 40703, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 40959, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04677, maskMove17), (EN.Certificate.SharedKeys.v16172, maskMove18), (EN.Certificate.SharedKeys.v16662, maskMove19), (EN.Certificate.SharedKeys.v16662, maskMove20), (EN.Certificate.SharedKeys.v17909, maskMove21), (EN.Certificate.SharedKeys.v16662, maskMove22), (EN.Certificate.SharedKeys.v17909, maskMove23), (EN.Certificate.SharedKeys.v17909, maskMove24), (EN.Certificate.SharedKeys.v21616, maskMove25), (EN.Certificate.SharedKeys.v21736, maskMove26), (EN.Certificate.SharedKeys.v22462, maskMove27), (EN.Certificate.SharedKeys.v22462, maskMove28), (EN.Certificate.SharedKeys.v23146, maskMove29), (EN.Certificate.SharedKeys.v22462, maskMove30), (EN.Certificate.SharedKeys.v23146, maskMove31), (EN.Certificate.SharedKeys.v23146, maskMove32), (EN.Certificate.SharedKeys.v23465, maskMove33), (EN.Certificate.SharedKeys.v21736, maskMove34), (EN.Certificate.SharedKeys.v22462, maskMove35), (EN.Certificate.SharedKeys.v22462, maskMove36), (EN.Certificate.SharedKeys.v23146, maskMove37), (EN.Certificate.SharedKeys.v22462, maskMove38), (EN.Certificate.SharedKeys.v23146, maskMove39), (EN.Certificate.SharedKeys.v23146, maskMove40), (EN.Certificate.SharedKeys.v23465, maskMove41), (EN.Certificate.SharedKeys.v23602, maskMove42), (EN.Certificate.SharedKeys.v23895, maskMove43), (EN.Certificate.SharedKeys.v23895, maskMove44), (EN.Certificate.SharedKeys.v24078, maskMove45), (EN.Certificate.SharedKeys.v23895, maskMove46), (EN.Certificate.SharedKeys.v24078, maskMove47), (EN.Certificate.SharedKeys.v24078, maskMove48), (EN.Certificate.SharedKeys.v24126, maskMove49)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨639, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (42079) 67108864, #[(⟨6, 639, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2551, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6655, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39415, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39423, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39679, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39934, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39935, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40574, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40703, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40958, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04676, maskMove50), (EN.Certificate.SharedKeys.v16499, maskMove51), (EN.Certificate.SharedKeys.v16662, maskMove19), (EN.Certificate.SharedKeys.v17838, maskMove52), (EN.Certificate.SharedKeys.v17909, maskMove21), (EN.Certificate.SharedKeys.v17838, maskMove53), (EN.Certificate.SharedKeys.v17909, maskMove23), (EN.Certificate.SharedKeys.v21601, maskMove54), (EN.Certificate.SharedKeys.v21616, maskMove25), (EN.Certificate.SharedKeys.v22414, maskMove55), (EN.Certificate.SharedKeys.v22462, maskMove27), (EN.Certificate.SharedKeys.v23095, maskMove56), (EN.Certificate.SharedKeys.v23146, maskMove29), (EN.Certificate.SharedKeys.v23095, maskMove57), (EN.Certificate.SharedKeys.v23146, maskMove31), (EN.Certificate.SharedKeys.v23431, maskMove58), (EN.Certificate.SharedKeys.v23465, maskMove33), (EN.Certificate.SharedKeys.v22414, maskMove59), (EN.Certificate.SharedKeys.v22462, maskMove35), (EN.Certificate.SharedKeys.v23095, maskMove60), (EN.Certificate.SharedKeys.v23146, maskMove37), (EN.Certificate.SharedKeys.v23095, maskMove61), (EN.Certificate.SharedKeys.v23146, maskMove39), (EN.Certificate.SharedKeys.v23431, maskMove62), (EN.Certificate.SharedKeys.v23465, maskMove41), (EN.Certificate.SharedKeys.v23853, maskMove63), (EN.Certificate.SharedKeys.v23895, maskMove43), (EN.Certificate.SharedKeys.v24033, maskMove64), (EN.Certificate.SharedKeys.v24078, maskMove45), (EN.Certificate.SharedKeys.v24033, maskMove65), (EN.Certificate.SharedKeys.v24078, maskMove47), (EN.Certificate.SharedKeys.v24107, maskMove66), (EN.Certificate.SharedKeys.v24126, maskMove49)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (42079) 67108864, #[(⟨6, 639, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2551, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6655, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39415, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39423, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39679, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39934, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39935, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40574, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40703, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40958, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def row10 : WeightedRow := ⟨mkRat (42079) 67108864, #[(⟨6, 639, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2551, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6655, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39415, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39423, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39679, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39934, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39935, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40574, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40703, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40958, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨639, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-831219) 67108864, #[(⟨6, 639, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39471, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 39551, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 39678, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 39679, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 39934, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40511, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 40575, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 40702, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 40703, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 40958, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04675, maskMove79), (EN.Certificate.SharedKeys.v21669, maskMove67), (EN.Certificate.SharedKeys.v21736, maskMove26), (EN.Certificate.SharedKeys.v22414, maskMove55), (EN.Certificate.SharedKeys.v22462, maskMove27), (EN.Certificate.SharedKeys.v22414, maskMove68), (EN.Certificate.SharedKeys.v22462, maskMove28), (EN.Certificate.SharedKeys.v23095, maskMove56), (EN.Certificate.SharedKeys.v23146, maskMove29), (EN.Certificate.SharedKeys.v22414, maskMove69), (EN.Certificate.SharedKeys.v22462, maskMove30), (EN.Certificate.SharedKeys.v23095, maskMove57), (EN.Certificate.SharedKeys.v23146, maskMove31), (EN.Certificate.SharedKeys.v23095, maskMove70), (EN.Certificate.SharedKeys.v23146, maskMove32), (EN.Certificate.SharedKeys.v23431, maskMove58), (EN.Certificate.SharedKeys.v23465, maskMove33), (EN.Certificate.SharedKeys.v23581, maskMove71), (EN.Certificate.SharedKeys.v23602, maskMove42), (EN.Certificate.SharedKeys.v23853, maskMove63), (EN.Certificate.SharedKeys.v23895, maskMove43), (EN.Certificate.SharedKeys.v23853, maskMove72), (EN.Certificate.SharedKeys.v23895, maskMove44), (EN.Certificate.SharedKeys.v24033, maskMove64), (EN.Certificate.SharedKeys.v24078, maskMove45), (EN.Certificate.SharedKeys.v23853, maskMove73), (EN.Certificate.SharedKeys.v23895, maskMove46), (EN.Certificate.SharedKeys.v24033, maskMove65), (EN.Certificate.SharedKeys.v24078, maskMove47), (EN.Certificate.SharedKeys.v24033, maskMove74), (EN.Certificate.SharedKeys.v24078, maskMove48), (EN.Certificate.SharedKeys.v24107, maskMove66), (EN.Certificate.SharedKeys.v24126, maskMove49)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex4 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-831219) 67108864, #[(⟨6, 639, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39471, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 39551, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 39678, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 39679, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 39934, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40511, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 40575, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 40702, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 40703, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 40958, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-618281) 33554432, #[(⟨5, 191, 3, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 3, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1791, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5887, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6143, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02387, maskMove0), (EN.Certificate.SharedKeys.v04683, maskMove17), (EN.Certificate.SharedKeys.v06953, maskMove80), (EN.Certificate.SharedKeys.v06953, maskMove81), (EN.Certificate.SharedKeys.v09448, maskMove82), (EN.Certificate.SharedKeys.v06965, maskMove83), (EN.Certificate.SharedKeys.v09455, maskMove84), (EN.Certificate.SharedKeys.v09455, maskMove85), (EN.Certificate.SharedKeys.v12270, maskMove86), (EN.Certificate.SharedKeys.v12470, maskMove2), (EN.Certificate.SharedKeys.v13312, maskMove4), (EN.Certificate.SharedKeys.v13312, maskMove6), (EN.Certificate.SharedKeys.v14233, maskMove8), (EN.Certificate.SharedKeys.v13318, maskMove10), (EN.Certificate.SharedKeys.v14240, maskMove12), (EN.Certificate.SharedKeys.v14240, maskMove14), (EN.Certificate.SharedKeys.v14480, maskMove16)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-1082959) 67108864, #[(⟨5, 191, 3, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 3, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 759, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02386, maskMove87), (EN.Certificate.SharedKeys.v05939, maskMove88), (EN.Certificate.SharedKeys.v06953, maskMove80), (EN.Certificate.SharedKeys.v09013, maskMove89), (EN.Certificate.SharedKeys.v09448, maskMove82), (EN.Certificate.SharedKeys.v09020, maskMove90), (EN.Certificate.SharedKeys.v09455, maskMove84), (EN.Certificate.SharedKeys.v12191, maskMove91), (EN.Certificate.SharedKeys.v12270, maskMove86), (EN.Certificate.SharedKeys.v13079, maskMove92), (EN.Certificate.SharedKeys.v13312, maskMove4), (EN.Certificate.SharedKeys.v13957, maskMove7), (EN.Certificate.SharedKeys.v14233, maskMove8), (EN.Certificate.SharedKeys.v13964, maskMove11), (EN.Certificate.SharedKeys.v14240, maskMove12), (EN.Certificate.SharedKeys.v14388, maskMove15), (EN.Certificate.SharedKeys.v14480, maskMove16)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-1082959) 67108864, #[(⟨5, 191, 3, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 3, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 759, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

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

end EN.Certificate.ReplayDegreeRows.Rows03744
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03760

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
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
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
  level := 5
  source := 2303
  destination := 2303
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 3327
  destination := 2559
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 18687
  destination := 2559
  witness := ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 19711
  destination := 6655
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 133375
  destination := 2559
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 134399
  destination := 6655
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 149759
  destination := 6655
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 150783
  destination := 39423
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 526591
  destination := 39487
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 527615
  destination := 39551
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 542975
  destination := 39551
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 543999
  destination := 39679
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 657663
  destination := 39551
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 658687
  destination := 39679
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 674047
  destination := 39679
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 675071
  destination := 39935
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1050879
  destination := 39487
  witness := ⟨#[0, 2, 3, 4, 6, 1, 5], #[0, 5, 1, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1051903
  destination := 39551
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1067263
  destination := 39551
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1068287
  destination := 39679
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1181951
  destination := 39551
  witness := ⟨#[0, 3, 4, 2, 6, 5, 1], #[0, 6, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1182975
  destination := 39679
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1198335
  destination := 39679
  witness := ⟨#[0, 4, 2, 3, 6, 5, 1], #[0, 6, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1199359
  destination := 39935
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1575167
  destination := 40511
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1576191
  destination := 40575
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1591551
  destination := 40575
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1592575
  destination := 40703
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1706239
  destination := 40575
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1707263
  destination := 40703
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1722623
  destination := 40703
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1723647
  destination := 40959
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 639
  destination := 639
  witness := ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 3295
  destination := 2551
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 19679
  destination := 6647
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 134367
  destination := 6647
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 150751
  destination := 39415
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 527583
  destination := 39550
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 543967
  destination := 39678
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 658655
  destination := 39678
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 675039
  destination := 39934
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 1051871
  destination := 39550
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 1068255
  destination := 39678
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 1182943
  destination := 39678
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1199327
  destination := 39934
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1576159
  destination := 40574
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1592543
  destination := 40702
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1707231
  destination := 40702
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1723615
  destination := 40958
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 133343
  destination := 2551
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 149727
  destination := 6647
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 657631
  destination := 39550
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 674015
  destination := 39678
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1181919
  destination := 39550
  witness := ⟨#[0, 3, 4, 2, 6, 5, 1], #[0, 6, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1198303
  destination := 39678
  witness := ⟨#[0, 4, 2, 3, 6, 5, 1], #[0, 6, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 1706207
  destination := 40574
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 1722591
  destination := 40702
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 526559
  destination := 39471
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 542943
  destination := 39550
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1575135
  destination := 40510
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 1591519
  destination := 40574
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1050847
  destination := 39471
  witness := ⟨#[0, 2, 3, 4, 6, 1, 5], #[0, 5, 1, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1067231
  destination := 39550
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 3
  source := 695
  destination := 191
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 3
  source := 703
  destination := 255
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 3
  source := 759
  destination := 255
  witness := ⟨#[2, 0, 3, 1, 4], #[1, 3, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 3
  source := 767
  destination := 511
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 3
  source := 951
  destination := 255
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 3
  source := 959
  destination := 511
  witness := ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 3
  source := 1015
  destination := 511
  witness := ⟨#[3, 0, 1, 2, 4], #[1, 2, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 3
  source := 1023
  destination := 1023
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 3
  source := 255
  destination := 255
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 3
  source := 447
  destination := 255
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 3
  source := 511
  destination := 511
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 3
  source := 439
  destination := 191
  witness := ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 3
  source := 503
  destination := 255
  witness := ⟨#[2, 0, 1, 3, 4], #[1, 2, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 4
  source := 895
  destination := 767
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 4
  source := 2687
  destination := 767
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 4
  source := 2943
  destination := 1791
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 4
  source := 27519
  destination := 6143
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 3
  source := 191
  destination := 191
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 4
  source := 879
  destination := 759
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 4
  source := 2927
  destination := 1783
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 4
  source := 27503
  destination := 6142
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 4
  source := 8815
  destination := 759
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 4
  source := 25199
  destination := 5950
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨191, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-1639641) 67108864, #[(⟨5, 191, 3, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 3, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 759, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1791, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5879, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6142, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02385, maskMove0), (EN.Certificate.SharedKeys.v05963, maskMove1), (EN.Certificate.SharedKeys.v06965, maskMove2), (EN.Certificate.SharedKeys.v09020, maskMove3), (EN.Certificate.SharedKeys.v09455, maskMove4), (EN.Certificate.SharedKeys.v09020, maskMove5), (EN.Certificate.SharedKeys.v09455, maskMove6), (EN.Certificate.SharedKeys.v12191, maskMove7), (EN.Certificate.SharedKeys.v12270, maskMove8), (EN.Certificate.SharedKeys.v13126, maskMove9), (EN.Certificate.SharedKeys.v13318, maskMove10), (EN.Certificate.SharedKeys.v13964, maskMove11), (EN.Certificate.SharedKeys.v14240, maskMove12), (EN.Certificate.SharedKeys.v13964, maskMove13), (EN.Certificate.SharedKeys.v14240, maskMove14), (EN.Certificate.SharedKeys.v14388, maskMove15), (EN.Certificate.SharedKeys.v14480, maskMove16)]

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
  replayPatternAt 3 ⟨191, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-1014745) 16777216, #[(⟨5, 191, 3, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 3, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 5873, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 5951, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6142, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02384, maskMove0), (EN.Certificate.SharedKeys.v11963, maskMove17), (EN.Certificate.SharedKeys.v12470, maskMove18), (EN.Certificate.SharedKeys.v13079, maskMove19), (EN.Certificate.SharedKeys.v13312, maskMove20), (EN.Certificate.SharedKeys.v13079, maskMove21), (EN.Certificate.SharedKeys.v13312, maskMove22), (EN.Certificate.SharedKeys.v13957, maskMove23), (EN.Certificate.SharedKeys.v14233, maskMove24), (EN.Certificate.SharedKeys.v13126, maskMove9), (EN.Certificate.SharedKeys.v13318, maskMove10), (EN.Certificate.SharedKeys.v13964, maskMove11), (EN.Certificate.SharedKeys.v14240, maskMove12), (EN.Certificate.SharedKeys.v13964, maskMove13), (EN.Certificate.SharedKeys.v14240, maskMove14), (EN.Certificate.SharedKeys.v14388, maskMove15), (EN.Certificate.SharedKeys.v14480, maskMove16)]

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
  replayPatternAt 4 ⟨639, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (477125) 67108864, #[(⟨6, 639, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2303, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6655, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39423, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39935, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39935, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40511, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40703, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40959, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04683, maskMove25), (EN.Certificate.SharedKeys.v16173, maskMove26), (EN.Certificate.SharedKeys.v16663, maskMove27), (EN.Certificate.SharedKeys.v16663, maskMove28), (EN.Certificate.SharedKeys.v17910, maskMove29), (EN.Certificate.SharedKeys.v16665, maskMove30), (EN.Certificate.SharedKeys.v17911, maskMove31), (EN.Certificate.SharedKeys.v17911, maskMove32), (EN.Certificate.SharedKeys.v21617, maskMove33), (EN.Certificate.SharedKeys.v21738, maskMove34), (EN.Certificate.SharedKeys.v22465, maskMove35), (EN.Certificate.SharedKeys.v22465, maskMove36), (EN.Certificate.SharedKeys.v23149, maskMove37), (EN.Certificate.SharedKeys.v22466, maskMove38), (EN.Certificate.SharedKeys.v23150, maskMove39), (EN.Certificate.SharedKeys.v23150, maskMove40), (EN.Certificate.SharedKeys.v23468, maskMove41), (EN.Certificate.SharedKeys.v21747, maskMove42), (EN.Certificate.SharedKeys.v22470, maskMove43), (EN.Certificate.SharedKeys.v22470, maskMove44), (EN.Certificate.SharedKeys.v23154, maskMove45), (EN.Certificate.SharedKeys.v22471, maskMove46), (EN.Certificate.SharedKeys.v23155, maskMove47), (EN.Certificate.SharedKeys.v23155, maskMove48), (EN.Certificate.SharedKeys.v23472, maskMove49), (EN.Certificate.SharedKeys.v23605, maskMove50), (EN.Certificate.SharedKeys.v23899, maskMove51), (EN.Certificate.SharedKeys.v23899, maskMove52), (EN.Certificate.SharedKeys.v24082, maskMove53), (EN.Certificate.SharedKeys.v23900, maskMove54), (EN.Certificate.SharedKeys.v24083, maskMove55), (EN.Certificate.SharedKeys.v24083, maskMove56), (EN.Certificate.SharedKeys.v24129, maskMove57)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨639, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-24019) 33554432, #[(⟨6, 639, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2551, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39423, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40958, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04682, maskMove58), (EN.Certificate.SharedKeys.v16500, maskMove59), (EN.Certificate.SharedKeys.v16663, maskMove27), (EN.Certificate.SharedKeys.v17839, maskMove60), (EN.Certificate.SharedKeys.v17910, maskMove29), (EN.Certificate.SharedKeys.v17840, maskMove61), (EN.Certificate.SharedKeys.v17911, maskMove31), (EN.Certificate.SharedKeys.v21602, maskMove62), (EN.Certificate.SharedKeys.v21617, maskMove33), (EN.Certificate.SharedKeys.v22417, maskMove63), (EN.Certificate.SharedKeys.v22465, maskMove35), (EN.Certificate.SharedKeys.v23098, maskMove64), (EN.Certificate.SharedKeys.v23149, maskMove37), (EN.Certificate.SharedKeys.v23099, maskMove65), (EN.Certificate.SharedKeys.v23150, maskMove39), (EN.Certificate.SharedKeys.v23434, maskMove66), (EN.Certificate.SharedKeys.v23468, maskMove41), (EN.Certificate.SharedKeys.v22422, maskMove67), (EN.Certificate.SharedKeys.v22470, maskMove43), (EN.Certificate.SharedKeys.v23103, maskMove68), (EN.Certificate.SharedKeys.v23154, maskMove45), (EN.Certificate.SharedKeys.v23104, maskMove69), (EN.Certificate.SharedKeys.v23155, maskMove47), (EN.Certificate.SharedKeys.v23438, maskMove70), (EN.Certificate.SharedKeys.v23472, maskMove49), (EN.Certificate.SharedKeys.v23857, maskMove71), (EN.Certificate.SharedKeys.v23899, maskMove51), (EN.Certificate.SharedKeys.v24037, maskMove72), (EN.Certificate.SharedKeys.v24082, maskMove53), (EN.Certificate.SharedKeys.v24038, maskMove73), (EN.Certificate.SharedKeys.v24083, maskMove55), (EN.Certificate.SharedKeys.v24110, maskMove74), (EN.Certificate.SharedKeys.v24129, maskMove57)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-24019) 33554432, #[(⟨6, 639, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2551, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6655, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39423, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39934, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40958, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨639, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-81383) 16777216, #[(⟨6, 639, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 3, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2551, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2559, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6655, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39415, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39423, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39934, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39934, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40703, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40958, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04681, maskMove25), (EN.Certificate.SharedKeys.v16502, maskMove75), (EN.Certificate.SharedKeys.v16665, maskMove30), (EN.Certificate.SharedKeys.v17840, maskMove61), (EN.Certificate.SharedKeys.v17911, maskMove31), (EN.Certificate.SharedKeys.v17840, maskMove76), (EN.Certificate.SharedKeys.v17911, maskMove32), (EN.Certificate.SharedKeys.v21602, maskMove62), (EN.Certificate.SharedKeys.v21617, maskMove33), (EN.Certificate.SharedKeys.v22418, maskMove77), (EN.Certificate.SharedKeys.v22466, maskMove38), (EN.Certificate.SharedKeys.v23099, maskMove65), (EN.Certificate.SharedKeys.v23150, maskMove39), (EN.Certificate.SharedKeys.v23099, maskMove78), (EN.Certificate.SharedKeys.v23150, maskMove40), (EN.Certificate.SharedKeys.v23434, maskMove66), (EN.Certificate.SharedKeys.v23468, maskMove41), (EN.Certificate.SharedKeys.v22423, maskMove79), (EN.Certificate.SharedKeys.v22471, maskMove46), (EN.Certificate.SharedKeys.v23104, maskMove69), (EN.Certificate.SharedKeys.v23155, maskMove47), (EN.Certificate.SharedKeys.v23104, maskMove80), (EN.Certificate.SharedKeys.v23155, maskMove48), (EN.Certificate.SharedKeys.v23438, maskMove70), (EN.Certificate.SharedKeys.v23472, maskMove49), (EN.Certificate.SharedKeys.v23858, maskMove81), (EN.Certificate.SharedKeys.v23900, maskMove54), (EN.Certificate.SharedKeys.v24038, maskMove73), (EN.Certificate.SharedKeys.v24083, maskMove55), (EN.Certificate.SharedKeys.v24038, maskMove82), (EN.Certificate.SharedKeys.v24083, maskMove56), (EN.Certificate.SharedKeys.v24110, maskMove74), (EN.Certificate.SharedKeys.v24129, maskMove57)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex3 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨639, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-509203) 33554432, #[(⟨6, 639, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39471, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39934, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40511, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40575, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40702, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40703, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40958, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04680, maskMove25), (EN.Certificate.SharedKeys.v21671, maskMove83), (EN.Certificate.SharedKeys.v21738, maskMove34), (EN.Certificate.SharedKeys.v22417, maskMove63), (EN.Certificate.SharedKeys.v22465, maskMove35), (EN.Certificate.SharedKeys.v22417, maskMove84), (EN.Certificate.SharedKeys.v22465, maskMove36), (EN.Certificate.SharedKeys.v23098, maskMove64), (EN.Certificate.SharedKeys.v23149, maskMove37), (EN.Certificate.SharedKeys.v22418, maskMove77), (EN.Certificate.SharedKeys.v22466, maskMove38), (EN.Certificate.SharedKeys.v23099, maskMove65), (EN.Certificate.SharedKeys.v23150, maskMove39), (EN.Certificate.SharedKeys.v23099, maskMove78), (EN.Certificate.SharedKeys.v23150, maskMove40), (EN.Certificate.SharedKeys.v23434, maskMove66), (EN.Certificate.SharedKeys.v23468, maskMove41), (EN.Certificate.SharedKeys.v23584, maskMove85), (EN.Certificate.SharedKeys.v23605, maskMove50), (EN.Certificate.SharedKeys.v23857, maskMove71), (EN.Certificate.SharedKeys.v23899, maskMove51), (EN.Certificate.SharedKeys.v23857, maskMove86), (EN.Certificate.SharedKeys.v23899, maskMove52), (EN.Certificate.SharedKeys.v24037, maskMove72), (EN.Certificate.SharedKeys.v24082, maskMove53), (EN.Certificate.SharedKeys.v23858, maskMove81), (EN.Certificate.SharedKeys.v23900, maskMove54), (EN.Certificate.SharedKeys.v24038, maskMove73), (EN.Certificate.SharedKeys.v24083, maskMove55), (EN.Certificate.SharedKeys.v24038, maskMove82), (EN.Certificate.SharedKeys.v24083, maskMove56), (EN.Certificate.SharedKeys.v24110, maskMove74), (EN.Certificate.SharedKeys.v24129, maskMove57)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex4 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨639, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (248487) 67108864, #[(⟨6, 639, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 639, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39471, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39678, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39679, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39678, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39679, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39934, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40510, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40511, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40575, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40702, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40703, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40958, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40959, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04679, maskMove25), (EN.Certificate.SharedKeys.v21680, maskMove87), (EN.Certificate.SharedKeys.v21747, maskMove42), (EN.Certificate.SharedKeys.v22422, maskMove67), (EN.Certificate.SharedKeys.v22470, maskMove43), (EN.Certificate.SharedKeys.v22422, maskMove88), (EN.Certificate.SharedKeys.v22470, maskMove44), (EN.Certificate.SharedKeys.v23103, maskMove68), (EN.Certificate.SharedKeys.v23154, maskMove45), (EN.Certificate.SharedKeys.v22423, maskMove79), (EN.Certificate.SharedKeys.v22471, maskMove46), (EN.Certificate.SharedKeys.v23104, maskMove69), (EN.Certificate.SharedKeys.v23155, maskMove47), (EN.Certificate.SharedKeys.v23104, maskMove80), (EN.Certificate.SharedKeys.v23155, maskMove48), (EN.Certificate.SharedKeys.v23438, maskMove70), (EN.Certificate.SharedKeys.v23472, maskMove49), (EN.Certificate.SharedKeys.v23584, maskMove85), (EN.Certificate.SharedKeys.v23605, maskMove50), (EN.Certificate.SharedKeys.v23857, maskMove71), (EN.Certificate.SharedKeys.v23899, maskMove51), (EN.Certificate.SharedKeys.v23857, maskMove86), (EN.Certificate.SharedKeys.v23899, maskMove52), (EN.Certificate.SharedKeys.v24037, maskMove72), (EN.Certificate.SharedKeys.v24082, maskMove53), (EN.Certificate.SharedKeys.v23858, maskMove81), (EN.Certificate.SharedKeys.v23900, maskMove54), (EN.Certificate.SharedKeys.v24038, maskMove73), (EN.Certificate.SharedKeys.v24083, maskMove55), (EN.Certificate.SharedKeys.v24038, maskMove82), (EN.Certificate.SharedKeys.v24083, maskMove56), (EN.Certificate.SharedKeys.v24110, maskMove74), (EN.Certificate.SharedKeys.v24129, maskMove57)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00639.vertex5 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 2 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-558541) 16777216, #[(⟨4, 63, 0, 0, #[0, 0, 0, 2]⟩, 1), (⟨4, 63, 0, 0, #[0, 0, 0, 3]⟩, -1), (⟨5, 191, 4, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 2, 0, 0, 0]⟩, -2), (⟨5, 511, 0, 0, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 255, 7, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 2, 0, 0]⟩, -2), (⟨5, 1023, 0, 0, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00680, maskMove89), (EN.Certificate.SharedKeys.v02403, maskMove90), (EN.Certificate.SharedKeys.v03349, maskMove91), (EN.Certificate.SharedKeys.v03349, maskMove92), (EN.Certificate.SharedKeys.v03647, maskMove93), (EN.Certificate.SharedKeys.v03518, maskMove94), (EN.Certificate.SharedKeys.v03711, maskMove95), (EN.Certificate.SharedKeys.v03711, maskMove96), (EN.Certificate.SharedKeys.v03761, maskMove97)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex3 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 2 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-248601) 16777216, #[(⟨4, 63, 0, 0, #[0, 0, 0, 2]⟩, 1), (⟨4, 63, 0, 0, #[0, 1, 0, 2]⟩, -1), (⟨5, 191, 0, 0, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 0, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 511, 0, 0, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 511, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 1023, 0, 0, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00685, maskMove98), (EN.Certificate.SharedKeys.v02281, maskMove0), (EN.Certificate.SharedKeys.v03279, maskMove99), (EN.Certificate.SharedKeys.v03340, maskMove100), (EN.Certificate.SharedKeys.v03643, maskMove101), (EN.Certificate.SharedKeys.v03349, maskMove91), (EN.Certificate.SharedKeys.v03647, maskMove93), (EN.Certificate.SharedKeys.v03711, maskMove95), (EN.Certificate.SharedKeys.v03761, maskMove97)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-248601) 16777216, #[(⟨4, 63, 0, 0, #[0, 0, 0, 2]⟩, 1), (⟨4, 63, 0, 0, #[0, 1, 0, 2]⟩, -1), (⟨5, 191, 0, 0, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 255, 0, 0, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 511, 0, 0, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 511, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 1023, 0, 0, #[0, 0, 0, 0, 2]⟩, -1)]⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  replayPatternAt 2 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-8205225) 67108864, #[(⟨4, 63, 0, 0, #[0, 0, 0, 2]⟩, 1), (⟨4, 63, 0, 0, #[0, 0, 1, 2]⟩, -1), (⟨5, 191, 4, 4, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 255, 7, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 2, 0]⟩, -2), (⟨5, 511, 2, 2, #[0, 0, 2, 0, 0]⟩, -2), (⟨5, 511, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 1023, 0, 0, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00682, maskMove89), (EN.Certificate.SharedKeys.v02393, maskMove102), (EN.Certificate.SharedKeys.v03340, maskMove100), (EN.Certificate.SharedKeys.v03340, maskMove103), (EN.Certificate.SharedKeys.v03643, maskMove101), (EN.Certificate.SharedKeys.v03518, maskMove94), (EN.Certificate.SharedKeys.v03711, maskMove95), (EN.Certificate.SharedKeys.v03711, maskMove96), (EN.Certificate.SharedKeys.v03761, maskMove97)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00063.vertex2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨191, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-374605) 67108864, #[(⟨5, 191, 4, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 4, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 639, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1791, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5887, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 12, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6143, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02403, maskMove0), (EN.Certificate.SharedKeys.v04688, maskMove25), (EN.Certificate.SharedKeys.v06972, maskMove104), (EN.Certificate.SharedKeys.v06972, maskMove105), (EN.Certificate.SharedKeys.v09460, maskMove106), (EN.Certificate.SharedKeys.v07010, maskMove2), (EN.Certificate.SharedKeys.v09474, maskMove4), (EN.Certificate.SharedKeys.v09474, maskMove6), (EN.Certificate.SharedKeys.v12275, maskMove8), (EN.Certificate.SharedKeys.v12510, maskMove18), (EN.Certificate.SharedKeys.v13369, maskMove20), (EN.Certificate.SharedKeys.v13369, maskMove22), (EN.Certificate.SharedKeys.v14306, maskMove24), (EN.Certificate.SharedKeys.v13388, maskMove10), (EN.Certificate.SharedKeys.v14320, maskMove12), (EN.Certificate.SharedKeys.v14320, maskMove14), (EN.Certificate.SharedKeys.v14485, maskMove107)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨191, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-273685) 33554432, #[(⟨5, 191, 4, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 4, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 759, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02402, maskMove108), (EN.Certificate.SharedKeys.v05910, maskMove109), (EN.Certificate.SharedKeys.v06972, maskMove104), (EN.Certificate.SharedKeys.v09033, maskMove110), (EN.Certificate.SharedKeys.v09460, maskMove106), (EN.Certificate.SharedKeys.v09054, maskMove3), (EN.Certificate.SharedKeys.v09474, maskMove4), (EN.Certificate.SharedKeys.v12203, maskMove7), (EN.Certificate.SharedKeys.v12275, maskMove8), (EN.Certificate.SharedKeys.v13059, maskMove19), (EN.Certificate.SharedKeys.v13369, maskMove20), (EN.Certificate.SharedKeys.v14030, maskMove23), (EN.Certificate.SharedKeys.v14306, maskMove24), (EN.Certificate.SharedKeys.v14044, maskMove11), (EN.Certificate.SharedKeys.v14320, maskMove12), (EN.Certificate.SharedKeys.v14393, maskMove111), (EN.Certificate.SharedKeys.v14485, maskMove107)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00191.vertex1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-273685) 33554432, #[(⟨5, 191, 4, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 4, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 759, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1791, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6142, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨191, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-322555) 67108864, #[(⟨5, 191, 4, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 191, 4, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 759, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 767, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1791, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5879, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 12, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6142, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02401, maskMove0), (EN.Certificate.SharedKeys.v05967, maskMove112), (EN.Certificate.SharedKeys.v07010, maskMove2), (EN.Certificate.SharedKeys.v09054, maskMove3), (EN.Certificate.SharedKeys.v09474, maskMove4), (EN.Certificate.SharedKeys.v09054, maskMove5), (EN.Certificate.SharedKeys.v09474, maskMove6), (EN.Certificate.SharedKeys.v12203, maskMove7), (EN.Certificate.SharedKeys.v12275, maskMove8), (EN.Certificate.SharedKeys.v13138, maskMove113), (EN.Certificate.SharedKeys.v13388, maskMove10), (EN.Certificate.SharedKeys.v14044, maskMove11), (EN.Certificate.SharedKeys.v14320, maskMove12), (EN.Certificate.SharedKeys.v14044, maskMove13), (EN.Certificate.SharedKeys.v14320, maskMove14), (EN.Certificate.SharedKeys.v14393, maskMove111), (EN.Certificate.SharedKeys.v14485, maskMove107)]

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

end EN.Certificate.ReplayDegreeRows.Rows03760
end
