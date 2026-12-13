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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P002
public import ENReplay.Keys.P003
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
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows04288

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
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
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
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 3
  source := 855
  destination := 254
  witness := ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 3
  source := 863
  destination := 255
  witness := ⟨#[1, 2, 3, 4, 0], #[4, 0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 3
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 319
  destination := 127
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 2111
  destination := 127
  witness := ⟨#[0, 2, 1, 4, 5, 3], #[0, 2, 1, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 4
  source := 2367
  destination := 639
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 8255
  destination := 671
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 4
  source := 8511
  destination := 703
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 10303
  destination := 703
  witness := ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 4
  source := 10559
  destination := 767
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 16447
  destination := 671
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 16703
  destination := 703
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 18495
  destination := 703
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 18751
  destination := 767
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 24639
  destination := 927
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 24895
  destination := 959
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 26687
  destination := 959
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 26943
  destination := 1023
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 16431
  destination := 663
  witness := ⟨#[0, 2, 3, 5, 1, 4], #[0, 4, 1, 2, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 16687
  destination := 701
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 18479
  destination := 701
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 18735
  destination := 766
  witness := ⟨#[0, 2, 3, 5, 4, 1], #[0, 5, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 24623
  destination := 926
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 4
  source := 24879
  destination := 958
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 4
  source := 26671
  destination := 958
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 4
  source := 26927
  destination := 1022
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 3
  source := 31
  destination := 31
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 4
  source := 303
  destination := 123
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 4
  source := 2351
  destination := 635
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 4
  source := 8495
  destination := 701
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 4
  source := 10543
  destination := 766
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 4
  source := 8239
  destination := 663
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 4
  source := 10287
  destination := 701
  witness := ⟨#[0, 4, 1, 3, 5, 2], #[0, 2, 5, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 4
  source := 663
  destination := 663
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 2359
  destination := 2359
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 3383
  destination := 2863
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 18743
  destination := 2875
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 19767
  destination := 6831
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 133431
  destination := 2875
  witness := ⟨#[0, 2, 4, 1, 3, 6, 5], #[0, 3, 1, 4, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 134455
  destination := 6831
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 149815
  destination := 39471
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 150839
  destination := 39535
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 526647
  destination := 2878
  witness := ⟨#[0, 4, 2, 3, 1, 6, 5], #[0, 4, 2, 3, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 527671
  destination := 39479
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 543031
  destination := 6845
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 544055
  destination := 39543
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 657719
  destination := 6845
  witness := ⟨#[0, 4, 5, 1, 2, 6, 3], #[0, 3, 4, 6, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 658743
  destination := 39543
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 674103
  destination := 39550
  witness := ⟨#[0, 5, 3, 4, 1, 6, 2], #[0, 4, 6, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 675127
  destination := 41967
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1050935
  destination := 41953
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1051959
  destination := 41955
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1067319
  destination := 42103
  witness := ⟨#[0, 3, 1, 6, 4, 5, 2], #[0, 2, 6, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1068343
  destination := 42223
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1182007
  destination := 42103
  witness := ⟨#[0, 3, 6, 1, 4, 5, 2], #[0, 3, 6, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1183031
  destination := 42223
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 1198391
  destination := 42415
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 1199415
  destination := 42479
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 1575223
  destination := 42109
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 1576247
  destination := 42423
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 1591607
  destination := 42235
  witness := ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 1592631
  destination := 42487
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1706295
  destination := 42235
  witness := ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1707319
  destination := 42487
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1722679
  destination := 42493
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1723703
  destination := 42495
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 3351
  destination := 2545
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 19735
  destination := 6827
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 134423
  destination := 6827
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 150807
  destination := 39533
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 527639
  destination := 39475
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 544023
  destination := 39541
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 658711
  destination := 39541
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 675095
  destination := 41966
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 1051927
  destination := 39538
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 1068311
  destination := 42222
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 1182999
  destination := 42222
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1199383
  destination := 42478
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 1576215
  destination := 42422
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1592599
  destination := 42486
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1707287
  destination := 42486
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 1723671
  destination := 42494
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 663
  destination := 663
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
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
  source := 1067287
  destination := 42101
  witness := ⟨#[0, 3, 1, 6, 4, 5, 2], #[0, 2, 6, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 1198359
  destination := 42414
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 1591575
  destination := 42234
  witness := ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 1722647
  destination := 42492
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 526615
  destination := 2862
  witness := ⟨#[0, 4, 2, 3, 1, 6, 5], #[0, 4, 2, 3, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 657687
  destination := 6841
  witness := ⟨#[0, 4, 5, 1, 2, 6, 3], #[0, 3, 4, 6, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 5
  source := 1575191
  destination := 42108
  witness := ⟨#[0, 6, 3, 4, 1, 5, 2], #[0, 4, 6, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 5
  source := 1706263
  destination := 42234
  witness := ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 5
  source := 1050903
  destination := 39522
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 5
  source := 1181975
  destination := 42101
  witness := ⟨#[0, 3, 6, 1, 4, 5, 2], #[0, 3, 6, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 3
  source := 207
  destination := 207
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 4
  source := 671
  destination := 671
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 4
  source := 927
  destination := 927
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 4
  source := 2719
  destination := 927
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 4
  source := 2975
  destination := 1887
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 4
  source := 8863
  destination := 927
  witness := ⟨#[0, 2, 4, 1, 3, 5], #[0, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 4
  source := 9119
  destination := 1887
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 4
  source := 10911
  destination := 5919
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 4
  source := 11167
  destination := 5951
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 4
  source := 17055
  destination := 927
  witness := ⟨#[0, 4, 2, 3, 1, 5], #[0, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove115 : CheckedMaskMove where
  level := 4
  source := 17311
  destination := 5919
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove116 : CheckedMaskMove where
  level := 4
  source := 19103
  destination := 1887
  witness := ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove117 : CheckedMaskMove where
  level := 4
  source := 19359
  destination := 5951
  witness := ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove118 : CheckedMaskMove where
  level := 4
  source := 25247
  destination := 1887
  witness := ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove119 : CheckedMaskMove where
  level := 4
  source := 25503
  destination := 5951
  witness := ⟨#[0, 3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove120 : CheckedMaskMove where
  level := 4
  source := 27295
  destination := 5951
  witness := ⟨#[0, 5, 3, 4, 1, 2], #[0, 4, 5, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove121 : CheckedMaskMove where
  level := 4
  source := 27551
  destination := 6655
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove122 : CheckedMaskMove where
  level := 4
  source := 911
  destination := 761
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove123 : CheckedMaskMove where
  level := 4
  source := 2959
  destination := 1883
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove124 : CheckedMaskMove where
  level := 4
  source := 9103
  destination := 1883
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove125 : CheckedMaskMove where
  level := 4
  source := 11151
  destination := 5949
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove126 : CheckedMaskMove where
  level := 4
  source := 17295
  destination := 5911
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove127 : CheckedMaskMove where
  level := 4
  source := 19343
  destination := 5949
  witness := ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove128 : CheckedMaskMove where
  level := 4
  source := 25487
  destination := 5949
  witness := ⟨#[0, 3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove129 : CheckedMaskMove where
  level := 4
  source := 27535
  destination := 6654
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove130 : CheckedMaskMove where
  level := 3
  source := 207
  destination := 207
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove131 : CheckedMaskMove where
  level := 4
  source := 2703
  destination := 761
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove132 : CheckedMaskMove where
  level := 4
  source := 10895
  destination := 5911
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove133 : CheckedMaskMove where
  level := 4
  source := 19087
  destination := 1883
  witness := ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove134 : CheckedMaskMove where
  level := 4
  source := 27279
  destination := 5949
  witness := ⟨#[0, 5, 3, 4, 1, 2], #[0, 4, 5, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 2 ⟨15, (1, 2), (1, 2), #[1, 0, 0, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-2347335) 33554432, #[(⟨4, 15, 3, 3, #[1, 0, 0, 0]⟩, 1), (⟨4, 15, 3, 3, #[1, 0, 0, 1]⟩, -1), (⟨5, 185, 7, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 207, 6, 6, #[1, 0, 0, 0, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 1, 0, 0, 0]⟩, -2), (⟨5, 223, 6, 6, #[1, 0, 0, 0, 0]⟩, -2), (⟨5, 254, 7, 7, #[0, 1, 0, 0, 0]⟩, -1), (⟨5, 255, 7, 7, #[0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00460, maskMove0), (EN.Certificate.SharedKeys.v02019, maskMove1), (EN.Certificate.SharedKeys.v02501, maskMove2), (EN.Certificate.SharedKeys.v02727, maskMove3), (EN.Certificate.SharedKeys.v03070, maskMove4), (EN.Certificate.SharedKeys.v02727, maskMove5), (EN.Certificate.SharedKeys.v03070, maskMove6), (EN.Certificate.SharedKeys.v03269, maskMove7), (EN.Certificate.SharedKeys.v03515, maskMove8)]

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
  replayPatternAt 3 ⟨31, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-84825) 16777216, #[(⟨5, 31, 4, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 31, 4, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 63, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 671, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 127, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 703, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 639, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 671, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 927, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 959, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 767, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1023, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00994, maskMove9), (EN.Certificate.SharedKeys.v03870, maskMove10), (EN.Certificate.SharedKeys.v04199, maskMove11), (EN.Certificate.SharedKeys.v04199, maskMove12), (EN.Certificate.SharedKeys.v04685, maskMove13), (EN.Certificate.SharedKeys.v04896, maskMove14), (EN.Certificate.SharedKeys.v05810, maskMove15), (EN.Certificate.SharedKeys.v05810, maskMove16), (EN.Certificate.SharedKeys.v07006, maskMove17), (EN.Certificate.SharedKeys.v04898, maskMove18), (EN.Certificate.SharedKeys.v05812, maskMove19), (EN.Certificate.SharedKeys.v05812, maskMove20), (EN.Certificate.SharedKeys.v07007, maskMove21), (EN.Certificate.SharedKeys.v07403, maskMove22), (EN.Certificate.SharedKeys.v08062, maskMove23), (EN.Certificate.SharedKeys.v08062, maskMove24), (EN.Certificate.SharedKeys.v08224, maskMove25)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨31, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-392625) 67108864, #[(⟨5, 31, 4, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 31, 4, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 663, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 701, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 703, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 766, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 926, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 927, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 959, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 1022, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1023, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00987, maskMove9), (EN.Certificate.SharedKeys.v04850, maskMove26), (EN.Certificate.SharedKeys.v04898, maskMove18), (EN.Certificate.SharedKeys.v05668, maskMove27), (EN.Certificate.SharedKeys.v05812, maskMove19), (EN.Certificate.SharedKeys.v05668, maskMove28), (EN.Certificate.SharedKeys.v05812, maskMove20), (EN.Certificate.SharedKeys.v06807, maskMove29), (EN.Certificate.SharedKeys.v07007, maskMove21), (EN.Certificate.SharedKeys.v07293, maskMove30), (EN.Certificate.SharedKeys.v07403, maskMove22), (EN.Certificate.SharedKeys.v07862, maskMove31), (EN.Certificate.SharedKeys.v08062, maskMove23), (EN.Certificate.SharedKeys.v07862, maskMove32), (EN.Certificate.SharedKeys.v08062, maskMove24), (EN.Certificate.SharedKeys.v08134, maskMove33), (EN.Certificate.SharedKeys.v08224, maskMove25)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex4 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨31, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (494259) 67108864, #[(⟨5, 31, 4, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 31, 4, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 123, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 127, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 635, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 639, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1023, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00990, maskMove34), (EN.Certificate.SharedKeys.v04051, maskMove35), (EN.Certificate.SharedKeys.v04199, maskMove11), (EN.Certificate.SharedKeys.v04621, maskMove36), (EN.Certificate.SharedKeys.v04685, maskMove13), (EN.Certificate.SharedKeys.v05666, maskMove37), (EN.Certificate.SharedKeys.v05810, maskMove15), (EN.Certificate.SharedKeys.v06806, maskMove38), (EN.Certificate.SharedKeys.v07006, maskMove17), (EN.Certificate.SharedKeys.v05668, maskMove27), (EN.Certificate.SharedKeys.v05812, maskMove19), (EN.Certificate.SharedKeys.v06807, maskMove29), (EN.Certificate.SharedKeys.v07007, maskMove21), (EN.Certificate.SharedKeys.v07862, maskMove31), (EN.Certificate.SharedKeys.v08062, maskMove23), (EN.Certificate.SharedKeys.v08134, maskMove33), (EN.Certificate.SharedKeys.v08224, maskMove25)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (494259) 67108864, #[(⟨5, 31, 4, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 31, 4, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 123, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 127, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 635, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 639, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 701, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 703, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 958, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 766, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1023, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨31, (1, 2), (1, 2), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-831159) 16777216, #[(⟨5, 31, 4, 4, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 31, 4, 4, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 663, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 671, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 926, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 927, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 701, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 703, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 958, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 959, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 766, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 767, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1022, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1023, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00988, maskMove9), (EN.Certificate.SharedKeys.v04847, maskMove39), (EN.Certificate.SharedKeys.v04896, maskMove14), (EN.Certificate.SharedKeys.v05666, maskMove37), (EN.Certificate.SharedKeys.v05810, maskMove15), (EN.Certificate.SharedKeys.v05666, maskMove40), (EN.Certificate.SharedKeys.v05810, maskMove16), (EN.Certificate.SharedKeys.v06806, maskMove38), (EN.Certificate.SharedKeys.v07006, maskMove17), (EN.Certificate.SharedKeys.v07293, maskMove30), (EN.Certificate.SharedKeys.v07403, maskMove22), (EN.Certificate.SharedKeys.v07862, maskMove31), (EN.Certificate.SharedKeys.v08062, maskMove23), (EN.Certificate.SharedKeys.v07862, maskMove32), (EN.Certificate.SharedKeys.v08062, maskMove24), (EN.Certificate.SharedKeys.v08134, maskMove33), (EN.Certificate.SharedKeys.v08224, maskMove25)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00031.vertex3 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨663, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-503355) 67108864, #[(⟨6, 663, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2359, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6831, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39471, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39550, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41953, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42223, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42415, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42487, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42493, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04851, maskMove41), (EN.Certificate.SharedKeys.v16202, maskMove42), (EN.Certificate.SharedKeys.v16772, maskMove43), (EN.Certificate.SharedKeys.v16811, maskMove44), (EN.Certificate.SharedKeys.v18199, maskMove45), (EN.Certificate.SharedKeys.v16811, maskMove46), (EN.Certificate.SharedKeys.v18199, maskMove47), (EN.Certificate.SharedKeys.v21683, maskMove48), (EN.Certificate.SharedKeys.v22027, maskMove49), (EN.Certificate.SharedKeys.v16833, maskMove50), (EN.Certificate.SharedKeys.v21726, maskMove51), (EN.Certificate.SharedKeys.v18337, maskMove52), (EN.Certificate.SharedKeys.v22316, maskMove53), (EN.Certificate.SharedKeys.v18337, maskMove54), (EN.Certificate.SharedKeys.v22316, maskMove55), (EN.Certificate.SharedKeys.v22434, maskMove56), (EN.Certificate.SharedKeys.v24411, maskMove57), (EN.Certificate.SharedKeys.v24144, maskMove58), (EN.Certificate.SharedKeys.v24211, maskMove59), (EN.Certificate.SharedKeys.v24539, maskMove60), (EN.Certificate.SharedKeys.v24855, maskMove61), (EN.Certificate.SharedKeys.v24539, maskMove62), (EN.Certificate.SharedKeys.v24855, maskMove63), (EN.Certificate.SharedKeys.v25124, maskMove64), (EN.Certificate.SharedKeys.v25361, maskMove65), (EN.Certificate.SharedKeys.v24598, maskMove66), (EN.Certificate.SharedKeys.v25235, maskMove67), (EN.Certificate.SharedKeys.v24983, maskMove68), (EN.Certificate.SharedKeys.v25426, maskMove69), (EN.Certificate.SharedKeys.v24983, maskMove70), (EN.Certificate.SharedKeys.v25426, maskMove71), (EN.Certificate.SharedKeys.v25479, maskMove72), (EN.Certificate.SharedKeys.v25585, maskMove73)]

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
  replayPatternAt 4 ⟨663, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (17817) 67108864, #[(⟨6, 663, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6831, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39533, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 41966, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42223, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42478, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42487, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04850, maskMove41), (EN.Certificate.SharedKeys.v16414, maskMove74), (EN.Certificate.SharedKeys.v16772, maskMove43), (EN.Certificate.SharedKeys.v18054, maskMove75), (EN.Certificate.SharedKeys.v18199, maskMove45), (EN.Certificate.SharedKeys.v18054, maskMove76), (EN.Certificate.SharedKeys.v18199, maskMove47), (EN.Certificate.SharedKeys.v21957, maskMove77), (EN.Certificate.SharedKeys.v22027, maskMove49), (EN.Certificate.SharedKeys.v21701, maskMove78), (EN.Certificate.SharedKeys.v21726, maskMove51), (EN.Certificate.SharedKeys.v22216, maskMove79), (EN.Certificate.SharedKeys.v22316, maskMove53), (EN.Certificate.SharedKeys.v22216, maskMove80), (EN.Certificate.SharedKeys.v22316, maskMove55), (EN.Certificate.SharedKeys.v24363, maskMove81), (EN.Certificate.SharedKeys.v24411, maskMove57), (EN.Certificate.SharedKeys.v22107, maskMove82), (EN.Certificate.SharedKeys.v24211, maskMove59), (EN.Certificate.SharedKeys.v24800, maskMove83), (EN.Certificate.SharedKeys.v24855, maskMove61), (EN.Certificate.SharedKeys.v24800, maskMove84), (EN.Certificate.SharedKeys.v24855, maskMove63), (EN.Certificate.SharedKeys.v25332, maskMove85), (EN.Certificate.SharedKeys.v25361, maskMove65), (EN.Certificate.SharedKeys.v25189, maskMove86), (EN.Certificate.SharedKeys.v25235, maskMove67), (EN.Certificate.SharedKeys.v25390, maskMove87), (EN.Certificate.SharedKeys.v25426, maskMove69), (EN.Certificate.SharedKeys.v25390, maskMove88), (EN.Certificate.SharedKeys.v25426, maskMove71), (EN.Certificate.SharedKeys.v25527, maskMove89), (EN.Certificate.SharedKeys.v25585, maskMove73)]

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
  replayPatternAt 4 ⟨663, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (579957) 67108864, #[(⟨6, 663, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2859, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39471, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04849, maskMove90), (EN.Certificate.SharedKeys.v16716, maskMove91), (EN.Certificate.SharedKeys.v16811, maskMove44), (EN.Certificate.SharedKeys.v18054, maskMove75), (EN.Certificate.SharedKeys.v18199, maskMove45), (EN.Certificate.SharedKeys.v21663, maskMove92), (EN.Certificate.SharedKeys.v21683, maskMove48), (EN.Certificate.SharedKeys.v21957, maskMove77), (EN.Certificate.SharedKeys.v22027, maskMove49), (EN.Certificate.SharedKeys.v18246, maskMove93), (EN.Certificate.SharedKeys.v18337, maskMove52), (EN.Certificate.SharedKeys.v22216, maskMove79), (EN.Certificate.SharedKeys.v22316, maskMove53), (EN.Certificate.SharedKeys.v22356, maskMove94), (EN.Certificate.SharedKeys.v22434, maskMove56), (EN.Certificate.SharedKeys.v24363, maskMove81), (EN.Certificate.SharedKeys.v24411, maskMove57), (EN.Certificate.SharedKeys.v24510, maskMove95), (EN.Certificate.SharedKeys.v24539, maskMove60), (EN.Certificate.SharedKeys.v24800, maskMove83), (EN.Certificate.SharedKeys.v24855, maskMove61), (EN.Certificate.SharedKeys.v25085, maskMove96), (EN.Certificate.SharedKeys.v25124, maskMove64), (EN.Certificate.SharedKeys.v25332, maskMove85), (EN.Certificate.SharedKeys.v25361, maskMove65), (EN.Certificate.SharedKeys.v24928, maskMove97), (EN.Certificate.SharedKeys.v24983, maskMove68), (EN.Certificate.SharedKeys.v25390, maskMove87), (EN.Certificate.SharedKeys.v25426, maskMove69), (EN.Certificate.SharedKeys.v25450, maskMove98), (EN.Certificate.SharedKeys.v25479, maskMove72), (EN.Certificate.SharedKeys.v25527, maskMove89), (EN.Certificate.SharedKeys.v25585, maskMove73)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00663.vertex2 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (579957) 67108864, #[(⟨6, 663, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2859, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2875, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6827, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39463, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39471, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39533, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42103, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42222, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42414, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42486, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42492, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨663, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-2379) 33554432, #[(⟨6, 663, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2862, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2878, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6845, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39541, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39548, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39550, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42235, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42486, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42487, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42492, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04848, maskMove41), (EN.Certificate.SharedKeys.v16743, maskMove99), (EN.Certificate.SharedKeys.v16833, maskMove50), (EN.Certificate.SharedKeys.v21701, maskMove78), (EN.Certificate.SharedKeys.v21726, maskMove51), (EN.Certificate.SharedKeys.v18246, maskMove93), (EN.Certificate.SharedKeys.v18337, maskMove52), (EN.Certificate.SharedKeys.v22216, maskMove79), (EN.Certificate.SharedKeys.v22316, maskMove53), (EN.Certificate.SharedKeys.v18246, maskMove100), (EN.Certificate.SharedKeys.v18337, maskMove54), (EN.Certificate.SharedKeys.v22216, maskMove80), (EN.Certificate.SharedKeys.v22316, maskMove55), (EN.Certificate.SharedKeys.v22356, maskMove94), (EN.Certificate.SharedKeys.v22434, maskMove56), (EN.Certificate.SharedKeys.v24363, maskMove81), (EN.Certificate.SharedKeys.v24411, maskMove57), (EN.Certificate.SharedKeys.v24561, maskMove101), (EN.Certificate.SharedKeys.v24598, maskMove66), (EN.Certificate.SharedKeys.v25189, maskMove86), (EN.Certificate.SharedKeys.v25235, maskMove67), (EN.Certificate.SharedKeys.v24928, maskMove97), (EN.Certificate.SharedKeys.v24983, maskMove68), (EN.Certificate.SharedKeys.v25390, maskMove87), (EN.Certificate.SharedKeys.v25426, maskMove69), (EN.Certificate.SharedKeys.v24928, maskMove102), (EN.Certificate.SharedKeys.v24983, maskMove70), (EN.Certificate.SharedKeys.v25390, maskMove88), (EN.Certificate.SharedKeys.v25426, maskMove71), (EN.Certificate.SharedKeys.v25450, maskMove98), (EN.Certificate.SharedKeys.v25479, maskMove72), (EN.Certificate.SharedKeys.v25527, maskMove89), (EN.Certificate.SharedKeys.v25585, maskMove73)]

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
  replayPatternAt 4 ⟨663, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-129191) 8388608, #[(⟨6, 663, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 663, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39522, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41953, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42101, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42103, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42222, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42223, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42414, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42415, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42478, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42108, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42422, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42235, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42486, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42487, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42492, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42493, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04847, maskMove41), (EN.Certificate.SharedKeys.v21765, maskMove103), (EN.Certificate.SharedKeys.v24144, maskMove58), (EN.Certificate.SharedKeys.v22107, maskMove82), (EN.Certificate.SharedKeys.v24211, maskMove59), (EN.Certificate.SharedKeys.v24510, maskMove95), (EN.Certificate.SharedKeys.v24539, maskMove60), (EN.Certificate.SharedKeys.v24800, maskMove83), (EN.Certificate.SharedKeys.v24855, maskMove61), (EN.Certificate.SharedKeys.v24510, maskMove104), (EN.Certificate.SharedKeys.v24539, maskMove62), (EN.Certificate.SharedKeys.v24800, maskMove84), (EN.Certificate.SharedKeys.v24855, maskMove63), (EN.Certificate.SharedKeys.v25085, maskMove96), (EN.Certificate.SharedKeys.v25124, maskMove64), (EN.Certificate.SharedKeys.v25332, maskMove85), (EN.Certificate.SharedKeys.v25361, maskMove65), (EN.Certificate.SharedKeys.v24561, maskMove101), (EN.Certificate.SharedKeys.v24598, maskMove66), (EN.Certificate.SharedKeys.v25189, maskMove86), (EN.Certificate.SharedKeys.v25235, maskMove67), (EN.Certificate.SharedKeys.v24928, maskMove97), (EN.Certificate.SharedKeys.v24983, maskMove68), (EN.Certificate.SharedKeys.v25390, maskMove87), (EN.Certificate.SharedKeys.v25426, maskMove69), (EN.Certificate.SharedKeys.v24928, maskMove102), (EN.Certificate.SharedKeys.v24983, maskMove70), (EN.Certificate.SharedKeys.v25390, maskMove88), (EN.Certificate.SharedKeys.v25426, maskMove71), (EN.Certificate.SharedKeys.v25450, maskMove98), (EN.Certificate.SharedKeys.v25479, maskMove72), (EN.Certificate.SharedKeys.v25527, maskMove89), (EN.Certificate.SharedKeys.v25585, maskMove73)]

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
  replayPatternAt 3 ⟨207, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-577283) 33554432, #[(⟨5, 207, 0, 0, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5919, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02435, maskMove105), (EN.Certificate.SharedKeys.v04857, maskMove106), (EN.Certificate.SharedKeys.v07301, maskMove107), (EN.Certificate.SharedKeys.v07330, maskMove108), (EN.Certificate.SharedKeys.v10057, maskMove109), (EN.Certificate.SharedKeys.v07330, maskMove110), (EN.Certificate.SharedKeys.v10057, maskMove111), (EN.Certificate.SharedKeys.v12449, maskMove112), (EN.Certificate.SharedKeys.v13144, maskMove113), (EN.Certificate.SharedKeys.v07361, maskMove114), (EN.Certificate.SharedKeys.v12475, maskMove115), (EN.Certificate.SharedKeys.v10144, maskMove116), (EN.Certificate.SharedKeys.v13239, maskMove117), (EN.Certificate.SharedKeys.v10144, maskMove118), (EN.Certificate.SharedKeys.v13239, maskMove119), (EN.Certificate.SharedKeys.v13293, maskMove120), (EN.Certificate.SharedKeys.v14557, maskMove121)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-7047) 524288, #[(⟨5, 207, 0, 0, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6654, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02434, maskMove105), (EN.Certificate.SharedKeys.v06073, maskMove122), (EN.Certificate.SharedKeys.v07301, maskMove107), (EN.Certificate.SharedKeys.v09618, maskMove123), (EN.Certificate.SharedKeys.v10057, maskMove109), (EN.Certificate.SharedKeys.v09618, maskMove124), (EN.Certificate.SharedKeys.v10057, maskMove111), (EN.Certificate.SharedKeys.v12835, maskMove125), (EN.Certificate.SharedKeys.v13144, maskMove113), (EN.Certificate.SharedKeys.v12377, maskMove126), (EN.Certificate.SharedKeys.v12475, maskMove115), (EN.Certificate.SharedKeys.v12880, maskMove127), (EN.Certificate.SharedKeys.v13239, maskMove117), (EN.Certificate.SharedKeys.v12880, maskMove128), (EN.Certificate.SharedKeys.v13239, maskMove119), (EN.Certificate.SharedKeys.v14496, maskMove129), (EN.Certificate.SharedKeys.v14557, maskMove121)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (245) 131072, #[(⟨5, 207, 0, 0, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 0, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 761, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02433, maskMove130), (EN.Certificate.SharedKeys.v06167, maskMove131), (EN.Certificate.SharedKeys.v07330, maskMove108), (EN.Certificate.SharedKeys.v09618, maskMove123), (EN.Certificate.SharedKeys.v10057, maskMove109), (EN.Certificate.SharedKeys.v12340, maskMove132), (EN.Certificate.SharedKeys.v12449, maskMove112), (EN.Certificate.SharedKeys.v12835, maskMove125), (EN.Certificate.SharedKeys.v13144, maskMove113), (EN.Certificate.SharedKeys.v09672, maskMove133), (EN.Certificate.SharedKeys.v10144, maskMove116), (EN.Certificate.SharedKeys.v12880, maskMove127), (EN.Certificate.SharedKeys.v13239, maskMove117), (EN.Certificate.SharedKeys.v12934, maskMove134), (EN.Certificate.SharedKeys.v13293, maskMove120), (EN.Certificate.SharedKeys.v14496, maskMove129), (EN.Certificate.SharedKeys.v14557, maskMove121)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (245) 131072, #[(⟨5, 207, 0, 0, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 0, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 761, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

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

end EN.Certificate.ReplayDegreeRows.Rows04288
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04304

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
  source := 17039
  destination := 761
  witness := ⟨#[1, 4, 2, 3, 0, 5], #[4, 0, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 17055
  destination := 927
  witness := ⟨#[0, 4, 2, 3, 1, 5], #[0, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 4
  source := 17295
  destination := 5911
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 4
  source := 17311
  destination := 5919
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 4
  source := 19087
  destination := 1883
  witness := ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 19103
  destination := 1887
  witness := ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 4
  source := 19343
  destination := 5949
  witness := ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 4
  source := 19359
  destination := 5951
  witness := ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 4
  source := 25231
  destination := 1883
  witness := ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 25247
  destination := 1887
  witness := ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 25487
  destination := 5949
  witness := ⟨#[0, 3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 25503
  destination := 5951
  witness := ⟨#[0, 3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩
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
  level := 4
  source := 671
  destination := 671
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 2367
  destination := 2367
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 3391
  destination := 2879
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 18751
  destination := 2879
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 19775
  destination := 6847
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 133439
  destination := 2879
  witness := ⟨#[0, 2, 4, 1, 3, 6, 5], #[0, 3, 1, 4, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 134463
  destination := 6847
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 149823
  destination := 39487
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 150847
  destination := 39551
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 526655
  destination := 2879
  witness := ⟨#[0, 4, 2, 3, 1, 6, 5], #[0, 4, 2, 3, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 527679
  destination := 39487
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 543039
  destination := 6847
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 544063
  destination := 39551
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 657727
  destination := 6847
  witness := ⟨#[0, 4, 5, 1, 2, 6, 3], #[0, 3, 4, 6, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 658751
  destination := 39551
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 674111
  destination := 39551
  witness := ⟨#[0, 5, 3, 4, 1, 6, 2], #[0, 4, 6, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 675135
  destination := 41983
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 1050943
  destination := 42047
  witness := ⟨#[0, 1, 3, 4, 6, 2, 5], #[0, 1, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 1051967
  destination := 42111
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 1067327
  destination := 42111
  witness := ⟨#[0, 3, 1, 6, 4, 5, 2], #[0, 2, 6, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 1068351
  destination := 42239
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 1182015
  destination := 42111
  witness := ⟨#[0, 3, 6, 1, 4, 5, 2], #[0, 3, 6, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 1183039
  destination := 42239
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 1198399
  destination := 42431
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1199423
  destination := 42495
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1575231
  destination := 42111
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1576255
  destination := 42431
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1591615
  destination := 42239
  witness := ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1592639
  destination := 42495
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1706303
  destination := 42239
  witness := ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1707327
  destination := 42495
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1722687
  destination := 42495
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1723711
  destination := 43007
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 3359
  destination := 2863
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 19743
  destination := 6843
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 134431
  destination := 6843
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 150815
  destination := 39549
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 527647
  destination := 39479
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 544031
  destination := 39549
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 658719
  destination := 39549
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 675103
  destination := 41982
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1051935
  destination := 42109
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1068319
  destination := 42238
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1183007
  destination := 42238
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1199391
  destination := 42494
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1576223
  destination := 42430
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1592607
  destination := 42494
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 1707295
  destination := 42494
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 1723679
  destination := 43006
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 671
  destination := 671
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 18719
  destination := 2863
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 149791
  destination := 39479
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 543007
  destination := 6843
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 674079
  destination := 39549
  witness := ⟨#[0, 5, 3, 4, 1, 6, 2], #[0, 4, 6, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1067295
  destination := 42109
  witness := ⟨#[0, 3, 1, 6, 4, 5, 2], #[0, 2, 6, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1198367
  destination := 42430
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1591583
  destination := 42238
  witness := ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1722655
  destination := 42494
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 526623
  destination := 2863
  witness := ⟨#[0, 4, 2, 3, 1, 6, 5], #[0, 4, 2, 3, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 657695
  destination := 6843
  witness := ⟨#[0, 4, 5, 1, 2, 6, 3], #[0, 3, 4, 6, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1575199
  destination := 42109
  witness := ⟨#[0, 6, 3, 4, 1, 5, 2], #[0, 4, 6, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1706271
  destination := 42238
  witness := ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1050911
  destination := 41953
  witness := ⟨#[1, 2, 3, 4, 5, 0, 6], #[5, 0, 1, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1181983
  destination := 42109
  witness := ⟨#[0, 3, 6, 1, 4, 5, 2], #[0, 3, 6, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 927
  destination := 927
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 2719
  destination := 927
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 2975
  destination := 1887
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 8863
  destination := 927
  witness := ⟨#[0, 2, 4, 1, 3, 5], #[0, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 9119
  destination := 1887
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 10911
  destination := 5919
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 11167
  destination := 5951
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 3
  source := 207
  destination := 207
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 911
  destination := 761
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 2959
  destination := 1883
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 9103
  destination := 1883
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 11151
  destination := 5949
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 8847
  destination := 761
  witness := ⟨#[1, 2, 4, 0, 3, 5], #[3, 0, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 10895
  destination := 5911
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 1050943
  destination := 42047
  witness := ⟨#[0, 2, 1, 6, 5, 3, 4], #[0, 2, 1, 5, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 1182015
  destination := 42111
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 671
  destination := 671
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 133407
  destination := 2863
  witness := ⟨#[0, 2, 4, 1, 3, 6, 5], #[0, 3, 1, 4, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-257975) 33554432, #[(⟨5, 207, 0, 0, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 0, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 761, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02432, maskMove0), (EN.Certificate.SharedKeys.v06193, maskMove1), (EN.Certificate.SharedKeys.v07361, maskMove2), (EN.Certificate.SharedKeys.v12377, maskMove3), (EN.Certificate.SharedKeys.v12475, maskMove4), (EN.Certificate.SharedKeys.v09672, maskMove5), (EN.Certificate.SharedKeys.v10144, maskMove6), (EN.Certificate.SharedKeys.v12880, maskMove7), (EN.Certificate.SharedKeys.v13239, maskMove8), (EN.Certificate.SharedKeys.v09672, maskMove9), (EN.Certificate.SharedKeys.v10144, maskMove10), (EN.Certificate.SharedKeys.v12880, maskMove11), (EN.Certificate.SharedKeys.v13239, maskMove12), (EN.Certificate.SharedKeys.v12934, maskMove13), (EN.Certificate.SharedKeys.v13293, maskMove14), (EN.Certificate.SharedKeys.v14496, maskMove15), (EN.Certificate.SharedKeys.v14557, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex4 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨671, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-1537433) 33554432, #[(⟨6, 671, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39487, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42047, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42431, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42495, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42495, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04857, maskMove17), (EN.Certificate.SharedKeys.v16203, maskMove18), (EN.Certificate.SharedKeys.v16834, maskMove19), (EN.Certificate.SharedKeys.v16840, maskMove20), (EN.Certificate.SharedKeys.v18343, maskMove21), (EN.Certificate.SharedKeys.v16840, maskMove22), (EN.Certificate.SharedKeys.v18343, maskMove23), (EN.Certificate.SharedKeys.v21733, maskMove24), (EN.Certificate.SharedKeys.v22435, maskMove25), (EN.Certificate.SharedKeys.v16846, maskMove26), (EN.Certificate.SharedKeys.v21739, maskMove27), (EN.Certificate.SharedKeys.v18358, maskMove28), (EN.Certificate.SharedKeys.v22452, maskMove29), (EN.Certificate.SharedKeys.v18358, maskMove30), (EN.Certificate.SharedKeys.v22452, maskMove31), (EN.Certificate.SharedKeys.v22461, maskMove32), (EN.Certificate.SharedKeys.v24436, maskMove33), (EN.Certificate.SharedKeys.v24455, maskMove34), (EN.Certificate.SharedKeys.v24599, maskMove35), (EN.Certificate.SharedKeys.v24608, maskMove36), (EN.Certificate.SharedKeys.v25024, maskMove37), (EN.Certificate.SharedKeys.v24608, maskMove38), (EN.Certificate.SharedKeys.v25024, maskMove39), (EN.Certificate.SharedKeys.v25278, maskMove40), (EN.Certificate.SharedKeys.v25538, maskMove41), (EN.Certificate.SharedKeys.v24614, maskMove42), (EN.Certificate.SharedKeys.v25286, maskMove43), (EN.Certificate.SharedKeys.v25034, maskMove44), (EN.Certificate.SharedKeys.v25547, maskMove45), (EN.Certificate.SharedKeys.v25034, maskMove46), (EN.Certificate.SharedKeys.v25547, maskMove47), (EN.Certificate.SharedKeys.v25557, maskMove48), (EN.Certificate.SharedKeys.v25605, maskMove49)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨671, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (371661) 67108864, #[(⟨6, 671, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39549, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 41982, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42495, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43006, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04856, maskMove17), (EN.Certificate.SharedKeys.v16744, maskMove50), (EN.Certificate.SharedKeys.v16834, maskMove19), (EN.Certificate.SharedKeys.v18252, maskMove51), (EN.Certificate.SharedKeys.v18343, maskMove21), (EN.Certificate.SharedKeys.v18252, maskMove52), (EN.Certificate.SharedKeys.v18343, maskMove23), (EN.Certificate.SharedKeys.v22357, maskMove53), (EN.Certificate.SharedKeys.v22435, maskMove25), (EN.Certificate.SharedKeys.v21715, maskMove54), (EN.Certificate.SharedKeys.v21739, maskMove27), (EN.Certificate.SharedKeys.v22365, maskMove55), (EN.Certificate.SharedKeys.v22452, maskMove29), (EN.Certificate.SharedKeys.v22365, maskMove56), (EN.Certificate.SharedKeys.v22452, maskMove31), (EN.Certificate.SharedKeys.v24412, maskMove57), (EN.Certificate.SharedKeys.v24436, maskMove33), (EN.Certificate.SharedKeys.v24562, maskMove58), (EN.Certificate.SharedKeys.v24599, maskMove35), (EN.Certificate.SharedKeys.v24986, maskMove59), (EN.Certificate.SharedKeys.v25024, maskMove37), (EN.Certificate.SharedKeys.v24986, maskMove60), (EN.Certificate.SharedKeys.v25024, maskMove39), (EN.Certificate.SharedKeys.v25480, maskMove61), (EN.Certificate.SharedKeys.v25538, maskMove41), (EN.Certificate.SharedKeys.v25246, maskMove62), (EN.Certificate.SharedKeys.v25286, maskMove43), (EN.Certificate.SharedKeys.v25489, maskMove63), (EN.Certificate.SharedKeys.v25547, maskMove45), (EN.Certificate.SharedKeys.v25489, maskMove64), (EN.Certificate.SharedKeys.v25547, maskMove47), (EN.Certificate.SharedKeys.v25586, maskMove65), (EN.Certificate.SharedKeys.v25605, maskMove49)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex1 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨671, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (874821) 67108864, #[(⟨6, 671, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2863, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43006, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04855, maskMove66), (EN.Certificate.SharedKeys.v16751, maskMove67), (EN.Certificate.SharedKeys.v16840, maskMove20), (EN.Certificate.SharedKeys.v18252, maskMove51), (EN.Certificate.SharedKeys.v18343, maskMove21), (EN.Certificate.SharedKeys.v21708, maskMove68), (EN.Certificate.SharedKeys.v21733, maskMove24), (EN.Certificate.SharedKeys.v22357, maskMove53), (EN.Certificate.SharedKeys.v22435, maskMove25), (EN.Certificate.SharedKeys.v18261, maskMove69), (EN.Certificate.SharedKeys.v18358, maskMove28), (EN.Certificate.SharedKeys.v22365, maskMove55), (EN.Certificate.SharedKeys.v22452, maskMove29), (EN.Certificate.SharedKeys.v22374, maskMove70), (EN.Certificate.SharedKeys.v22461, maskMove32), (EN.Certificate.SharedKeys.v24412, maskMove57), (EN.Certificate.SharedKeys.v24436, maskMove33), (EN.Certificate.SharedKeys.v24570, maskMove71), (EN.Certificate.SharedKeys.v24608, maskMove36), (EN.Certificate.SharedKeys.v24986, maskMove59), (EN.Certificate.SharedKeys.v25024, maskMove37), (EN.Certificate.SharedKeys.v25238, maskMove72), (EN.Certificate.SharedKeys.v25278, maskMove40), (EN.Certificate.SharedKeys.v25480, maskMove61), (EN.Certificate.SharedKeys.v25538, maskMove41), (EN.Certificate.SharedKeys.v24996, maskMove73), (EN.Certificate.SharedKeys.v25034, maskMove44), (EN.Certificate.SharedKeys.v25489, maskMove63), (EN.Certificate.SharedKeys.v25547, maskMove45), (EN.Certificate.SharedKeys.v25499, maskMove74), (EN.Certificate.SharedKeys.v25557, maskMove48), (EN.Certificate.SharedKeys.v25586, maskMove65), (EN.Certificate.SharedKeys.v25605, maskMove49)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex2 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (874821) 67108864, #[(⟨6, 671, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2863, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43006, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨671, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (982251) 67108864, #[(⟨6, 671, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2863, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39549, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39549, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42495, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43006, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04854, maskMove17), (EN.Certificate.SharedKeys.v16758, maskMove75), (EN.Certificate.SharedKeys.v16846, maskMove26), (EN.Certificate.SharedKeys.v21715, maskMove54), (EN.Certificate.SharedKeys.v21739, maskMove27), (EN.Certificate.SharedKeys.v18261, maskMove69), (EN.Certificate.SharedKeys.v18358, maskMove28), (EN.Certificate.SharedKeys.v22365, maskMove55), (EN.Certificate.SharedKeys.v22452, maskMove29), (EN.Certificate.SharedKeys.v18261, maskMove76), (EN.Certificate.SharedKeys.v18358, maskMove30), (EN.Certificate.SharedKeys.v22365, maskMove56), (EN.Certificate.SharedKeys.v22452, maskMove31), (EN.Certificate.SharedKeys.v22374, maskMove70), (EN.Certificate.SharedKeys.v22461, maskMove32), (EN.Certificate.SharedKeys.v24412, maskMove57), (EN.Certificate.SharedKeys.v24436, maskMove33), (EN.Certificate.SharedKeys.v24584, maskMove77), (EN.Certificate.SharedKeys.v24614, maskMove42), (EN.Certificate.SharedKeys.v25246, maskMove62), (EN.Certificate.SharedKeys.v25286, maskMove43), (EN.Certificate.SharedKeys.v24996, maskMove73), (EN.Certificate.SharedKeys.v25034, maskMove44), (EN.Certificate.SharedKeys.v25489, maskMove63), (EN.Certificate.SharedKeys.v25547, maskMove45), (EN.Certificate.SharedKeys.v24996, maskMove78), (EN.Certificate.SharedKeys.v25034, maskMove46), (EN.Certificate.SharedKeys.v25489, maskMove64), (EN.Certificate.SharedKeys.v25547, maskMove47), (EN.Certificate.SharedKeys.v25499, maskMove74), (EN.Certificate.SharedKeys.v25557, maskMove48), (EN.Certificate.SharedKeys.v25586, maskMove65), (EN.Certificate.SharedKeys.v25605, maskMove49)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex4 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨671, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1498743) 67108864, #[(⟨6, 671, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 41953, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42047, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42111, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42238, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42430, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42495, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43006, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04853, maskMove17), (EN.Certificate.SharedKeys.v24139, maskMove79), (EN.Certificate.SharedKeys.v24455, maskMove34), (EN.Certificate.SharedKeys.v24562, maskMove58), (EN.Certificate.SharedKeys.v24599, maskMove35), (EN.Certificate.SharedKeys.v24570, maskMove71), (EN.Certificate.SharedKeys.v24608, maskMove36), (EN.Certificate.SharedKeys.v24986, maskMove59), (EN.Certificate.SharedKeys.v25024, maskMove37), (EN.Certificate.SharedKeys.v24570, maskMove80), (EN.Certificate.SharedKeys.v24608, maskMove38), (EN.Certificate.SharedKeys.v24986, maskMove60), (EN.Certificate.SharedKeys.v25024, maskMove39), (EN.Certificate.SharedKeys.v25238, maskMove72), (EN.Certificate.SharedKeys.v25278, maskMove40), (EN.Certificate.SharedKeys.v25480, maskMove61), (EN.Certificate.SharedKeys.v25538, maskMove41), (EN.Certificate.SharedKeys.v24584, maskMove77), (EN.Certificate.SharedKeys.v24614, maskMove42), (EN.Certificate.SharedKeys.v25246, maskMove62), (EN.Certificate.SharedKeys.v25286, maskMove43), (EN.Certificate.SharedKeys.v24996, maskMove73), (EN.Certificate.SharedKeys.v25034, maskMove44), (EN.Certificate.SharedKeys.v25489, maskMove63), (EN.Certificate.SharedKeys.v25547, maskMove45), (EN.Certificate.SharedKeys.v24996, maskMove78), (EN.Certificate.SharedKeys.v25034, maskMove46), (EN.Certificate.SharedKeys.v25489, maskMove64), (EN.Certificate.SharedKeys.v25547, maskMove47), (EN.Certificate.SharedKeys.v25499, maskMove74), (EN.Certificate.SharedKeys.v25557, maskMove48), (EN.Certificate.SharedKeys.v25586, maskMove65), (EN.Certificate.SharedKeys.v25605, maskMove49)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex5 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (155849) 67108864, #[(⟨5, 207, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5919, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6655, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02448, maskMove0), (EN.Certificate.SharedKeys.v04862, maskMove17), (EN.Certificate.SharedKeys.v07307, maskMove81), (EN.Certificate.SharedKeys.v07307, maskMove82), (EN.Certificate.SharedKeys.v10062, maskMove83), (EN.Certificate.SharedKeys.v07342, maskMove84), (EN.Certificate.SharedKeys.v10076, maskMove85), (EN.Certificate.SharedKeys.v12455, maskMove86), (EN.Certificate.SharedKeys.v13157, maskMove87), (EN.Certificate.SharedKeys.v07342, maskMove2), (EN.Certificate.SharedKeys.v12455, maskMove4), (EN.Certificate.SharedKeys.v10076, maskMove6), (EN.Certificate.SharedKeys.v13157, maskMove8), (EN.Certificate.SharedKeys.v10149, maskMove10), (EN.Certificate.SharedKeys.v13252, maskMove12), (EN.Certificate.SharedKeys.v13252, maskMove14), (EN.Certificate.SharedKeys.v14562, maskMove16)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-39653) 16777216, #[(⟨5, 207, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 761, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5911, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02447, maskMove88), (EN.Certificate.SharedKeys.v06092, maskMove89), (EN.Certificate.SharedKeys.v07307, maskMove81), (EN.Certificate.SharedKeys.v09623, maskMove90), (EN.Certificate.SharedKeys.v10062, maskMove83), (EN.Certificate.SharedKeys.v09630, maskMove91), (EN.Certificate.SharedKeys.v10076, maskMove85), (EN.Certificate.SharedKeys.v12842, maskMove92), (EN.Certificate.SharedKeys.v13157, maskMove87), (EN.Certificate.SharedKeys.v12347, maskMove3), (EN.Certificate.SharedKeys.v12455, maskMove4), (EN.Certificate.SharedKeys.v12842, maskMove7), (EN.Certificate.SharedKeys.v13157, maskMove8), (EN.Certificate.SharedKeys.v12893, maskMove11), (EN.Certificate.SharedKeys.v13252, maskMove12), (EN.Certificate.SharedKeys.v14501, maskMove15), (EN.Certificate.SharedKeys.v14562, maskMove16)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-39653) 16777216, #[(⟨5, 207, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 761, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1883, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02447, maskMove88), (EN.Certificate.SharedKeys.v06092, maskMove89), (EN.Certificate.SharedKeys.v07307, maskMove81), (EN.Certificate.SharedKeys.v09623, maskMove90), (EN.Certificate.SharedKeys.v10062, maskMove83), (EN.Certificate.SharedKeys.v09630, maskMove91), (EN.Certificate.SharedKeys.v10076, maskMove85), (EN.Certificate.SharedKeys.v12842, maskMove92), (EN.Certificate.SharedKeys.v13157, maskMove87), (EN.Certificate.SharedKeys.v12347, maskMove3), (EN.Certificate.SharedKeys.v12455, maskMove4), (EN.Certificate.SharedKeys.v12842, maskMove7), (EN.Certificate.SharedKeys.v13157, maskMove8), (EN.Certificate.SharedKeys.v12893, maskMove11), (EN.Certificate.SharedKeys.v13252, maskMove12), (EN.Certificate.SharedKeys.v14501, maskMove15), (EN.Certificate.SharedKeys.v14562, maskMove16)]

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
  replayPatternAt 3 ⟨207, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-29635) 16777216, #[(⟨5, 207, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 761, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6654, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02446, maskMove88), (EN.Certificate.SharedKeys.v06180, maskMove93), (EN.Certificate.SharedKeys.v07342, maskMove84), (EN.Certificate.SharedKeys.v09630, maskMove91), (EN.Certificate.SharedKeys.v10076, maskMove85), (EN.Certificate.SharedKeys.v12347, maskMove94), (EN.Certificate.SharedKeys.v12455, maskMove86), (EN.Certificate.SharedKeys.v12842, maskMove92), (EN.Certificate.SharedKeys.v13157, maskMove87), (EN.Certificate.SharedKeys.v09677, maskMove9), (EN.Certificate.SharedKeys.v10149, maskMove10), (EN.Certificate.SharedKeys.v12893, maskMove11), (EN.Certificate.SharedKeys.v13252, maskMove12), (EN.Certificate.SharedKeys.v12893, maskMove13), (EN.Certificate.SharedKeys.v13252, maskMove14), (EN.Certificate.SharedKeys.v14501, maskMove15), (EN.Certificate.SharedKeys.v14562, maskMove16)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex3 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-29635) 16777216, #[(⟨5, 207, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 761, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6654, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02446, maskMove88), (EN.Certificate.SharedKeys.v06180, maskMove93), (EN.Certificate.SharedKeys.v07342, maskMove84), (EN.Certificate.SharedKeys.v09630, maskMove91), (EN.Certificate.SharedKeys.v10076, maskMove85), (EN.Certificate.SharedKeys.v12347, maskMove94), (EN.Certificate.SharedKeys.v12455, maskMove86), (EN.Certificate.SharedKeys.v12842, maskMove92), (EN.Certificate.SharedKeys.v13157, maskMove87), (EN.Certificate.SharedKeys.v09677, maskMove9), (EN.Certificate.SharedKeys.v10149, maskMove10), (EN.Certificate.SharedKeys.v12893, maskMove11), (EN.Certificate.SharedKeys.v13252, maskMove12), (EN.Certificate.SharedKeys.v12893, maskMove13), (EN.Certificate.SharedKeys.v13252, maskMove14), (EN.Certificate.SharedKeys.v14501, maskMove15), (EN.Certificate.SharedKeys.v14562, maskMove16)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨671, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (1837) 4194304, #[(⟨6, 671, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39487, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 41983, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42047, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42431, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42495, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43007, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04862, maskMove17), (EN.Certificate.SharedKeys.v16204, maskMove18), (EN.Certificate.SharedKeys.v16835, maskMove19), (EN.Certificate.SharedKeys.v16835, maskMove20), (EN.Certificate.SharedKeys.v18344, maskMove21), (EN.Certificate.SharedKeys.v16842, maskMove22), (EN.Certificate.SharedKeys.v18346, maskMove23), (EN.Certificate.SharedKeys.v21734, maskMove24), (EN.Certificate.SharedKeys.v22437, maskMove25), (EN.Certificate.SharedKeys.v16842, maskMove26), (EN.Certificate.SharedKeys.v21734, maskMove27), (EN.Certificate.SharedKeys.v18346, maskMove28), (EN.Certificate.SharedKeys.v22437, maskMove29), (EN.Certificate.SharedKeys.v18359, maskMove30), (EN.Certificate.SharedKeys.v22454, maskMove31), (EN.Certificate.SharedKeys.v22454, maskMove32), (EN.Certificate.SharedKeys.v24437, maskMove33), (EN.Certificate.SharedKeys.v24456, maskMove95), (EN.Certificate.SharedKeys.v24601, maskMove35), (EN.Certificate.SharedKeys.v24601, maskMove36), (EN.Certificate.SharedKeys.v25025, maskMove37), (EN.Certificate.SharedKeys.v24610, maskMove96), (EN.Certificate.SharedKeys.v25026, maskMove39), (EN.Certificate.SharedKeys.v25279, maskMove40), (EN.Certificate.SharedKeys.v25539, maskMove41), (EN.Certificate.SharedKeys.v24610, maskMove42), (EN.Certificate.SharedKeys.v25279, maskMove43), (EN.Certificate.SharedKeys.v25026, maskMove44), (EN.Certificate.SharedKeys.v25539, maskMove45), (EN.Certificate.SharedKeys.v25035, maskMove46), (EN.Certificate.SharedKeys.v25549, maskMove47), (EN.Certificate.SharedKeys.v25549, maskMove48), (EN.Certificate.SharedKeys.v25606, maskMove49)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨671, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (21585) 4194304, #[(⟨6, 671, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2863, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39479, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42495, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42430, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43006, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04861, maskMove97), (EN.Certificate.SharedKeys.v16745, maskMove50), (EN.Certificate.SharedKeys.v16835, maskMove19), (EN.Certificate.SharedKeys.v18253, maskMove51), (EN.Certificate.SharedKeys.v18344, maskMove21), (EN.Certificate.SharedKeys.v18254, maskMove52), (EN.Certificate.SharedKeys.v18346, maskMove23), (EN.Certificate.SharedKeys.v22358, maskMove53), (EN.Certificate.SharedKeys.v22437, maskMove25), (EN.Certificate.SharedKeys.v21709, maskMove54), (EN.Certificate.SharedKeys.v21734, maskMove27), (EN.Certificate.SharedKeys.v22358, maskMove55), (EN.Certificate.SharedKeys.v22437, maskMove29), (EN.Certificate.SharedKeys.v22367, maskMove56), (EN.Certificate.SharedKeys.v22454, maskMove31), (EN.Certificate.SharedKeys.v24413, maskMove57), (EN.Certificate.SharedKeys.v24437, maskMove33), (EN.Certificate.SharedKeys.v24563, maskMove58), (EN.Certificate.SharedKeys.v24601, maskMove35), (EN.Certificate.SharedKeys.v24987, maskMove59), (EN.Certificate.SharedKeys.v25025, maskMove37), (EN.Certificate.SharedKeys.v24988, maskMove60), (EN.Certificate.SharedKeys.v25026, maskMove39), (EN.Certificate.SharedKeys.v25481, maskMove61), (EN.Certificate.SharedKeys.v25539, maskMove41), (EN.Certificate.SharedKeys.v25239, maskMove62), (EN.Certificate.SharedKeys.v25279, maskMove43), (EN.Certificate.SharedKeys.v25481, maskMove63), (EN.Certificate.SharedKeys.v25539, maskMove45), (EN.Certificate.SharedKeys.v25491, maskMove64), (EN.Certificate.SharedKeys.v25549, maskMove47), (EN.Certificate.SharedKeys.v25587, maskMove65), (EN.Certificate.SharedKeys.v25606, maskMove49)]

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
  replayPatternAt 4 ⟨671, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (21585) 4194304, #[(⟨6, 671, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2863, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6843, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42495, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42238, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43006, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04861, maskMove97), (EN.Certificate.SharedKeys.v16745, maskMove50), (EN.Certificate.SharedKeys.v16835, maskMove19), (EN.Certificate.SharedKeys.v18253, maskMove51), (EN.Certificate.SharedKeys.v18344, maskMove21), (EN.Certificate.SharedKeys.v18254, maskMove52), (EN.Certificate.SharedKeys.v18346, maskMove23), (EN.Certificate.SharedKeys.v22358, maskMove53), (EN.Certificate.SharedKeys.v22437, maskMove25), (EN.Certificate.SharedKeys.v21709, maskMove54), (EN.Certificate.SharedKeys.v21734, maskMove27), (EN.Certificate.SharedKeys.v22358, maskMove55), (EN.Certificate.SharedKeys.v22437, maskMove29), (EN.Certificate.SharedKeys.v22367, maskMove56), (EN.Certificate.SharedKeys.v22454, maskMove31), (EN.Certificate.SharedKeys.v24413, maskMove57), (EN.Certificate.SharedKeys.v24437, maskMove33), (EN.Certificate.SharedKeys.v24563, maskMove58), (EN.Certificate.SharedKeys.v24601, maskMove35), (EN.Certificate.SharedKeys.v24987, maskMove59), (EN.Certificate.SharedKeys.v25025, maskMove37), (EN.Certificate.SharedKeys.v24988, maskMove60), (EN.Certificate.SharedKeys.v25026, maskMove39), (EN.Certificate.SharedKeys.v25481, maskMove61), (EN.Certificate.SharedKeys.v25539, maskMove41), (EN.Certificate.SharedKeys.v25239, maskMove62), (EN.Certificate.SharedKeys.v25279, maskMove43), (EN.Certificate.SharedKeys.v25481, maskMove63), (EN.Certificate.SharedKeys.v25539, maskMove45), (EN.Certificate.SharedKeys.v25491, maskMove64), (EN.Certificate.SharedKeys.v25549, maskMove47), (EN.Certificate.SharedKeys.v25587, maskMove65), (EN.Certificate.SharedKeys.v25606, maskMove49)]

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
  replayPatternAt 4 ⟨671, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (52155) 33554432, #[(⟨6, 671, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2863, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 41982, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42495, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43006, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04860, maskMove97), (EN.Certificate.SharedKeys.v16753, maskMove98), (EN.Certificate.SharedKeys.v16842, maskMove22), (EN.Certificate.SharedKeys.v18254, maskMove52), (EN.Certificate.SharedKeys.v18346, maskMove23), (EN.Certificate.SharedKeys.v21709, maskMove68), (EN.Certificate.SharedKeys.v21734, maskMove24), (EN.Certificate.SharedKeys.v22358, maskMove53), (EN.Certificate.SharedKeys.v22437, maskMove25), (EN.Certificate.SharedKeys.v18262, maskMove76), (EN.Certificate.SharedKeys.v18359, maskMove30), (EN.Certificate.SharedKeys.v22367, maskMove56), (EN.Certificate.SharedKeys.v22454, maskMove31), (EN.Certificate.SharedKeys.v22367, maskMove70), (EN.Certificate.SharedKeys.v22454, maskMove32), (EN.Certificate.SharedKeys.v24413, maskMove57), (EN.Certificate.SharedKeys.v24437, maskMove33), (EN.Certificate.SharedKeys.v24573, maskMove80), (EN.Certificate.SharedKeys.v24610, maskMove96), (EN.Certificate.SharedKeys.v24988, maskMove60), (EN.Certificate.SharedKeys.v25026, maskMove39), (EN.Certificate.SharedKeys.v25239, maskMove72), (EN.Certificate.SharedKeys.v25279, maskMove40), (EN.Certificate.SharedKeys.v25481, maskMove61), (EN.Certificate.SharedKeys.v25539, maskMove41), (EN.Certificate.SharedKeys.v24997, maskMove78), (EN.Certificate.SharedKeys.v25035, maskMove46), (EN.Certificate.SharedKeys.v25491, maskMove64), (EN.Certificate.SharedKeys.v25549, maskMove47), (EN.Certificate.SharedKeys.v25491, maskMove74), (EN.Certificate.SharedKeys.v25549, maskMove48), (EN.Certificate.SharedKeys.v25587, maskMove65), (EN.Certificate.SharedKeys.v25606, maskMove49)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04304
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04320

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 4
  source := 671
  destination := 671
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 5
  source := 133407
  destination := 2863
  witness := ⟨#[0, 2, 4, 1, 3, 6, 5], #[0, 3, 1, 4, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 133439
  destination := 2879
  witness := ⟨#[0, 2, 4, 1, 3, 6, 5], #[0, 3, 1, 4, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 134431
  destination := 6843
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 134463
  destination := 6847
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 149791
  destination := 39479
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 149823
  destination := 39487
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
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
  source := 657695
  destination := 6843
  witness := ⟨#[0, 4, 5, 1, 2, 6, 3], #[0, 3, 4, 6, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 657727
  destination := 6847
  witness := ⟨#[0, 4, 5, 1, 2, 6, 3], #[0, 3, 4, 6, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 658719
  destination := 39549
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 658751
  destination := 39551
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 674079
  destination := 39549
  witness := ⟨#[0, 5, 3, 4, 1, 6, 2], #[0, 4, 6, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 674111
  destination := 39551
  witness := ⟨#[0, 5, 3, 4, 1, 6, 2], #[0, 4, 6, 2, 3, 1, 5]⟩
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
  source := 1181983
  destination := 42109
  witness := ⟨#[0, 3, 6, 1, 4, 5, 2], #[0, 3, 6, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1182015
  destination := 42111
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1183007
  destination := 42238
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1183039
  destination := 42239
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1198367
  destination := 42430
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1198399
  destination := 42431
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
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
  source := 1706271
  destination := 42238
  witness := ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1706303
  destination := 42239
  witness := ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1707295
  destination := 42494
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1707327
  destination := 42495
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1722655
  destination := 42494
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1722687
  destination := 42495
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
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
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 1050911
  destination := 41953
  witness := ⟨#[1, 2, 3, 4, 5, 0, 6], #[5, 0, 1, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 1050943
  destination := 42047
  witness := ⟨#[0, 2, 1, 6, 5, 3, 4], #[0, 2, 1, 5, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 1051935
  destination := 42109
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 1051967
  destination := 42111
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 1067295
  destination := 42109
  witness := ⟨#[0, 3, 1, 6, 4, 5, 2], #[0, 2, 6, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 1067327
  destination := 42111
  witness := ⟨#[0, 3, 1, 6, 4, 5, 2], #[0, 2, 6, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 1068319
  destination := 42238
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1068351
  destination := 42239
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1575199
  destination := 42109
  witness := ⟨#[0, 6, 3, 4, 1, 5, 2], #[0, 4, 6, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1575231
  destination := 42111
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1576223
  destination := 42430
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1576255
  destination := 42431
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1591583
  destination := 42238
  witness := ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1591615
  destination := 42239
  witness := ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1592607
  destination := 42494
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1592639
  destination := 42495
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 3
  source := 207
  destination := 207
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 4
  source := 927
  destination := 927
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 4
  source := 2719
  destination := 927
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 4
  source := 2975
  destination := 1887
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 4
  source := 8863
  destination := 927
  witness := ⟨#[0, 2, 4, 1, 3, 5], #[0, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 9119
  destination := 1887
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 4
  source := 10911
  destination := 5919
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 4
  source := 11167
  destination := 5951
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 17055
  destination := 927
  witness := ⟨#[0, 4, 2, 3, 1, 5], #[0, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 17311
  destination := 5919
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 19103
  destination := 1887
  witness := ⟨#[0, 5, 2, 4, 1, 3], #[0, 4, 2, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 19359
  destination := 5951
  witness := ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 25247
  destination := 1887
  witness := ⟨#[0, 5, 4, 2, 1, 3], #[0, 4, 3, 5, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 25503
  destination := 5951
  witness := ⟨#[0, 3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 27295
  destination := 5951
  witness := ⟨#[0, 5, 3, 4, 1, 2], #[0, 4, 5, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 27551
  destination := 6655
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 3
  source := 207
  destination := 207
  witness := ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 911
  destination := 761
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 2959
  destination := 1883
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 9103
  destination := 1883
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 11151
  destination := 5949
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 17295
  destination := 5911
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 19343
  destination := 5949
  witness := ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 25487
  destination := 5949
  witness := ⟨#[0, 3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 27535
  destination := 6654
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 3
  source := 207
  destination := 207
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 2703
  destination := 761
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 10895
  destination := 5911
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 19087
  destination := 1883
  witness := ⟨#[0, 5, 2, 4, 1, 3], #[0, 4, 2, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 27279
  destination := 5949
  witness := ⟨#[0, 5, 3, 4, 1, 2], #[0, 4, 5, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 2367
  destination := 2367
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 3391
  destination := 2879
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 18751
  destination := 2879
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 19775
  destination := 6847
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 526655
  destination := 2879
  witness := ⟨#[0, 4, 2, 3, 1, 6, 5], #[0, 4, 2, 3, 1, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 527679
  destination := 39487
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 543039
  destination := 6847
  witness := ⟨#[0, 5, 2, 4, 1, 6, 3], #[0, 4, 2, 6, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 544063
  destination := 39551
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 657727
  destination := 6847
  witness := ⟨#[0, 5, 4, 2, 1, 6, 3], #[0, 4, 3, 6, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 1050943
  destination := 42047
  witness := ⟨#[0, 1, 3, 4, 6, 2, 5], #[0, 1, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 1182015
  destination := 42111
  witness := ⟨#[0, 3, 6, 1, 4, 5, 2], #[0, 3, 6, 1, 4, 5, 2]⟩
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
  level := 5
  source := 1591615
  destination := 42239
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 1706303
  destination := 42239
  witness := ⟨#[0, 5, 4, 3, 2, 6, 1], #[0, 6, 4, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 671
  destination := 671
  witness := ⟨#[0, 4, 2, 3, 1, 5], #[0, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 3359
  destination := 2863
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 19743
  destination := 6843
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 527647
  destination := 39479
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 544031
  destination := 39549
  witness := ⟨#[0, 3, 1, 5, 4, 6, 2], #[0, 2, 6, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 4
  source := 671
  destination := 671
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 18719
  destination := 2863
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 5
  source := 543007
  destination := 6843
  witness := ⟨#[0, 5, 2, 4, 1, 6, 3], #[0, 4, 2, 6, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 5
  source := 1591583
  destination := 42238
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 5
  source := 1706271
  destination := 42238
  witness := ⟨#[0, 5, 4, 3, 2, 6, 1], #[0, 6, 4, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 5
  source := 543039
  destination := 6847
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 5
  source := 1050943
  destination := 42047
  witness := ⟨#[0, 2, 3, 4, 5, 1, 6], #[0, 5, 1, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 5
  source := 543007
  destination := 6843
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨671, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (52155) 33554432, #[(⟨6, 671, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2863, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 41982, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42495, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43006, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04860, maskMove0), (EN.Certificate.SharedKeys.v16753, maskMove1), (EN.Certificate.SharedKeys.v16842, maskMove2), (EN.Certificate.SharedKeys.v18254, maskMove3), (EN.Certificate.SharedKeys.v18346, maskMove4), (EN.Certificate.SharedKeys.v21709, maskMove5), (EN.Certificate.SharedKeys.v21734, maskMove6), (EN.Certificate.SharedKeys.v22358, maskMove7), (EN.Certificate.SharedKeys.v22437, maskMove8), (EN.Certificate.SharedKeys.v18262, maskMove9), (EN.Certificate.SharedKeys.v18359, maskMove10), (EN.Certificate.SharedKeys.v22367, maskMove11), (EN.Certificate.SharedKeys.v22454, maskMove12), (EN.Certificate.SharedKeys.v22367, maskMove13), (EN.Certificate.SharedKeys.v22454, maskMove14), (EN.Certificate.SharedKeys.v24413, maskMove15), (EN.Certificate.SharedKeys.v24437, maskMove16), (EN.Certificate.SharedKeys.v24573, maskMove17), (EN.Certificate.SharedKeys.v24610, maskMove18), (EN.Certificate.SharedKeys.v24988, maskMove19), (EN.Certificate.SharedKeys.v25026, maskMove20), (EN.Certificate.SharedKeys.v25239, maskMove21), (EN.Certificate.SharedKeys.v25279, maskMove22), (EN.Certificate.SharedKeys.v25481, maskMove23), (EN.Certificate.SharedKeys.v25539, maskMove24), (EN.Certificate.SharedKeys.v24997, maskMove25), (EN.Certificate.SharedKeys.v25035, maskMove26), (EN.Certificate.SharedKeys.v25491, maskMove27), (EN.Certificate.SharedKeys.v25549, maskMove28), (EN.Certificate.SharedKeys.v25491, maskMove29), (EN.Certificate.SharedKeys.v25549, maskMove30), (EN.Certificate.SharedKeys.v25587, maskMove31), (EN.Certificate.SharedKeys.v25606, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨671, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-383765) 67108864, #[(⟨6, 671, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 41953, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42047, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42111, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42238, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42111, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42238, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42430, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42431, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42495, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42238, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42495, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43006, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04859, maskMove33), (EN.Certificate.SharedKeys.v24140, maskMove34), (EN.Certificate.SharedKeys.v24456, maskMove35), (EN.Certificate.SharedKeys.v24563, maskMove36), (EN.Certificate.SharedKeys.v24601, maskMove37), (EN.Certificate.SharedKeys.v24563, maskMove38), (EN.Certificate.SharedKeys.v24601, maskMove39), (EN.Certificate.SharedKeys.v24987, maskMove40), (EN.Certificate.SharedKeys.v25025, maskMove41), (EN.Certificate.SharedKeys.v24573, maskMove17), (EN.Certificate.SharedKeys.v24610, maskMove18), (EN.Certificate.SharedKeys.v24988, maskMove19), (EN.Certificate.SharedKeys.v25026, maskMove20), (EN.Certificate.SharedKeys.v25239, maskMove21), (EN.Certificate.SharedKeys.v25279, maskMove22), (EN.Certificate.SharedKeys.v25481, maskMove23), (EN.Certificate.SharedKeys.v25539, maskMove24), (EN.Certificate.SharedKeys.v24573, maskMove42), (EN.Certificate.SharedKeys.v24610, maskMove43), (EN.Certificate.SharedKeys.v25239, maskMove44), (EN.Certificate.SharedKeys.v25279, maskMove45), (EN.Certificate.SharedKeys.v24988, maskMove46), (EN.Certificate.SharedKeys.v25026, maskMove47), (EN.Certificate.SharedKeys.v25481, maskMove48), (EN.Certificate.SharedKeys.v25539, maskMove49), (EN.Certificate.SharedKeys.v24997, maskMove25), (EN.Certificate.SharedKeys.v25035, maskMove26), (EN.Certificate.SharedKeys.v25491, maskMove27), (EN.Certificate.SharedKeys.v25549, maskMove28), (EN.Certificate.SharedKeys.v25491, maskMove29), (EN.Certificate.SharedKeys.v25549, maskMove30), (EN.Certificate.SharedKeys.v25587, maskMove31), (EN.Certificate.SharedKeys.v25606, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex5 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-550031) 67108864, #[(⟨5, 207, 0, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 927, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 5919, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5919, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6655, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02460, maskMove50), (EN.Certificate.SharedKeys.v04867, maskMove33), (EN.Certificate.SharedKeys.v07313, maskMove51), (EN.Certificate.SharedKeys.v07335, maskMove52), (EN.Certificate.SharedKeys.v10083, maskMove53), (EN.Certificate.SharedKeys.v07335, maskMove54), (EN.Certificate.SharedKeys.v10083, maskMove55), (EN.Certificate.SharedKeys.v12459, maskMove56), (EN.Certificate.SharedKeys.v13163, maskMove57), (EN.Certificate.SharedKeys.v07313, maskMove58), (EN.Certificate.SharedKeys.v12480, maskMove59), (EN.Certificate.SharedKeys.v10083, maskMove60), (EN.Certificate.SharedKeys.v13245, maskMove61), (EN.Certificate.SharedKeys.v10083, maskMove62), (EN.Certificate.SharedKeys.v13245, maskMove63), (EN.Certificate.SharedKeys.v13163, maskMove64), (EN.Certificate.SharedKeys.v14567, maskMove65)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-233035) 67108864, #[(⟨5, 207, 0, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 761, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6654, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02458, maskMove66), (EN.Certificate.SharedKeys.v06098, maskMove67), (EN.Certificate.SharedKeys.v07313, maskMove51), (EN.Certificate.SharedKeys.v09637, maskMove68), (EN.Certificate.SharedKeys.v10083, maskMove53), (EN.Certificate.SharedKeys.v09637, maskMove69), (EN.Certificate.SharedKeys.v10083, maskMove55), (EN.Certificate.SharedKeys.v12848, maskMove70), (EN.Certificate.SharedKeys.v13163, maskMove57), (EN.Certificate.SharedKeys.v12382, maskMove71), (EN.Certificate.SharedKeys.v12480, maskMove59), (EN.Certificate.SharedKeys.v12886, maskMove72), (EN.Certificate.SharedKeys.v13245, maskMove61), (EN.Certificate.SharedKeys.v12886, maskMove73), (EN.Certificate.SharedKeys.v13245, maskMove63), (EN.Certificate.SharedKeys.v14506, maskMove74), (EN.Certificate.SharedKeys.v14567, maskMove65)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-141069) 16777216, #[(⟨5, 207, 0, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 761, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5911, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02459, maskMove75), (EN.Certificate.SharedKeys.v06173, maskMove76), (EN.Certificate.SharedKeys.v07335, maskMove52), (EN.Certificate.SharedKeys.v09637, maskMove68), (EN.Certificate.SharedKeys.v10083, maskMove53), (EN.Certificate.SharedKeys.v12352, maskMove77), (EN.Certificate.SharedKeys.v12459, maskMove56), (EN.Certificate.SharedKeys.v12848, maskMove70), (EN.Certificate.SharedKeys.v13163, maskMove57), (EN.Certificate.SharedKeys.v09637, maskMove78), (EN.Certificate.SharedKeys.v10083, maskMove60), (EN.Certificate.SharedKeys.v12886, maskMove72), (EN.Certificate.SharedKeys.v13245, maskMove61), (EN.Certificate.SharedKeys.v12848, maskMove79), (EN.Certificate.SharedKeys.v13163, maskMove64), (EN.Certificate.SharedKeys.v14506, maskMove74), (EN.Certificate.SharedKeys.v14567, maskMove65)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-141069) 16777216, #[(⟨5, 207, 0, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 761, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5911, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-233035) 67108864, #[(⟨5, 207, 0, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 761, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02458, maskMove66), (EN.Certificate.SharedKeys.v06098, maskMove67), (EN.Certificate.SharedKeys.v07313, maskMove51), (EN.Certificate.SharedKeys.v09637, maskMove68), (EN.Certificate.SharedKeys.v10083, maskMove53), (EN.Certificate.SharedKeys.v09637, maskMove69), (EN.Certificate.SharedKeys.v10083, maskMove55), (EN.Certificate.SharedKeys.v12848, maskMove70), (EN.Certificate.SharedKeys.v13163, maskMove57), (EN.Certificate.SharedKeys.v12382, maskMove71), (EN.Certificate.SharedKeys.v12480, maskMove59), (EN.Certificate.SharedKeys.v12886, maskMove72), (EN.Certificate.SharedKeys.v13245, maskMove61), (EN.Certificate.SharedKeys.v12886, maskMove73), (EN.Certificate.SharedKeys.v13245, maskMove63), (EN.Certificate.SharedKeys.v14506, maskMove74), (EN.Certificate.SharedKeys.v14567, maskMove65)]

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
  replayPatternAt 4 ⟨671, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-1616885) 33554432, #[(⟨6, 671, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 2879, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39487, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39487, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 41983, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42047, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42111, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 42431, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42431, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43007, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04867, maskMove33), (EN.Certificate.SharedKeys.v16205, maskMove80), (EN.Certificate.SharedKeys.v16836, maskMove81), (EN.Certificate.SharedKeys.v16841, maskMove82), (EN.Certificate.SharedKeys.v18347, maskMove83), (EN.Certificate.SharedKeys.v16841, maskMove2), (EN.Certificate.SharedKeys.v18347, maskMove4), (EN.Certificate.SharedKeys.v21735, maskMove6), (EN.Certificate.SharedKeys.v22438, maskMove8), (EN.Certificate.SharedKeys.v16836, maskMove84), (EN.Certificate.SharedKeys.v21740, maskMove85), (EN.Certificate.SharedKeys.v18347, maskMove86), (EN.Certificate.SharedKeys.v22453, maskMove87), (EN.Certificate.SharedKeys.v18347, maskMove88), (EN.Certificate.SharedKeys.v22453, maskMove12), (EN.Certificate.SharedKeys.v22438, maskMove14), (EN.Certificate.SharedKeys.v24438, maskMove16), (EN.Certificate.SharedKeys.v24457, maskMove89), (EN.Certificate.SharedKeys.v24603, maskMove37), (EN.Certificate.SharedKeys.v24609, maskMove39), (EN.Certificate.SharedKeys.v25027, maskMove41), (EN.Certificate.SharedKeys.v24609, maskMove90), (EN.Certificate.SharedKeys.v25027, maskMove20), (EN.Certificate.SharedKeys.v25280, maskMove22), (EN.Certificate.SharedKeys.v25540, maskMove24), (EN.Certificate.SharedKeys.v24603, maskMove91), (EN.Certificate.SharedKeys.v25287, maskMove45), (EN.Certificate.SharedKeys.v25027, maskMove92), (EN.Certificate.SharedKeys.v25548, maskMove49), (EN.Certificate.SharedKeys.v25027, maskMove93), (EN.Certificate.SharedKeys.v25548, maskMove28), (EN.Certificate.SharedKeys.v25540, maskMove30), (EN.Certificate.SharedKeys.v25607, maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨671, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (198503) 67108864, #[(⟨6, 671, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2863, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39549, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 41982, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42495, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43006, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04865, maskMove94), (EN.Certificate.SharedKeys.v16746, maskMove95), (EN.Certificate.SharedKeys.v16836, maskMove81), (EN.Certificate.SharedKeys.v18255, maskMove96), (EN.Certificate.SharedKeys.v18347, maskMove83), (EN.Certificate.SharedKeys.v18255, maskMove3), (EN.Certificate.SharedKeys.v18347, maskMove4), (EN.Certificate.SharedKeys.v22359, maskMove7), (EN.Certificate.SharedKeys.v22438, maskMove8), (EN.Certificate.SharedKeys.v21716, maskMove97), (EN.Certificate.SharedKeys.v21740, maskMove85), (EN.Certificate.SharedKeys.v22366, maskMove98), (EN.Certificate.SharedKeys.v22453, maskMove87), (EN.Certificate.SharedKeys.v22366, maskMove11), (EN.Certificate.SharedKeys.v22453, maskMove12), (EN.Certificate.SharedKeys.v24414, maskMove15), (EN.Certificate.SharedKeys.v24438, maskMove16), (EN.Certificate.SharedKeys.v24565, maskMove36), (EN.Certificate.SharedKeys.v24603, maskMove37), (EN.Certificate.SharedKeys.v24989, maskMove40), (EN.Certificate.SharedKeys.v25027, maskMove41), (EN.Certificate.SharedKeys.v24989, maskMove19), (EN.Certificate.SharedKeys.v25027, maskMove20), (EN.Certificate.SharedKeys.v25482, maskMove23), (EN.Certificate.SharedKeys.v25540, maskMove24), (EN.Certificate.SharedKeys.v25247, maskMove44), (EN.Certificate.SharedKeys.v25287, maskMove45), (EN.Certificate.SharedKeys.v25490, maskMove48), (EN.Certificate.SharedKeys.v25548, maskMove49), (EN.Certificate.SharedKeys.v25490, maskMove27), (EN.Certificate.SharedKeys.v25548, maskMove28), (EN.Certificate.SharedKeys.v25588, maskMove31), (EN.Certificate.SharedKeys.v25607, maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨671, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (561451) 67108864, #[(⟨6, 671, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2863, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39479, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39549, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42430, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42495, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43006, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04866, maskMove99), (EN.Certificate.SharedKeys.v16752, maskMove100), (EN.Certificate.SharedKeys.v16841, maskMove82), (EN.Certificate.SharedKeys.v18255, maskMove96), (EN.Certificate.SharedKeys.v18347, maskMove83), (EN.Certificate.SharedKeys.v21710, maskMove5), (EN.Certificate.SharedKeys.v21735, maskMove6), (EN.Certificate.SharedKeys.v22359, maskMove7), (EN.Certificate.SharedKeys.v22438, maskMove8), (EN.Certificate.SharedKeys.v18255, maskMove101), (EN.Certificate.SharedKeys.v18347, maskMove86), (EN.Certificate.SharedKeys.v22366, maskMove98), (EN.Certificate.SharedKeys.v22453, maskMove87), (EN.Certificate.SharedKeys.v22359, maskMove13), (EN.Certificate.SharedKeys.v22438, maskMove14), (EN.Certificate.SharedKeys.v24414, maskMove15), (EN.Certificate.SharedKeys.v24438, maskMove16), (EN.Certificate.SharedKeys.v24571, maskMove38), (EN.Certificate.SharedKeys.v24609, maskMove39), (EN.Certificate.SharedKeys.v24989, maskMove40), (EN.Certificate.SharedKeys.v25027, maskMove41), (EN.Certificate.SharedKeys.v25240, maskMove21), (EN.Certificate.SharedKeys.v25280, maskMove22), (EN.Certificate.SharedKeys.v25482, maskMove23), (EN.Certificate.SharedKeys.v25540, maskMove24), (EN.Certificate.SharedKeys.v24989, maskMove102), (EN.Certificate.SharedKeys.v25027, maskMove92), (EN.Certificate.SharedKeys.v25490, maskMove48), (EN.Certificate.SharedKeys.v25548, maskMove49), (EN.Certificate.SharedKeys.v25482, maskMove29), (EN.Certificate.SharedKeys.v25540, maskMove30), (EN.Certificate.SharedKeys.v25588, maskMove31), (EN.Certificate.SharedKeys.v25607, maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex2 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (561451) 67108864, #[(⟨6, 671, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2863, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39479, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39549, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42430, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42495, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43006, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨671, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (198503) 67108864, #[(⟨6, 671, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2863, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39549, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39549, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42495, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43006, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04865, maskMove94), (EN.Certificate.SharedKeys.v16746, maskMove95), (EN.Certificate.SharedKeys.v16836, maskMove81), (EN.Certificate.SharedKeys.v18255, maskMove96), (EN.Certificate.SharedKeys.v18347, maskMove83), (EN.Certificate.SharedKeys.v18255, maskMove3), (EN.Certificate.SharedKeys.v18347, maskMove4), (EN.Certificate.SharedKeys.v22359, maskMove7), (EN.Certificate.SharedKeys.v22438, maskMove8), (EN.Certificate.SharedKeys.v21716, maskMove97), (EN.Certificate.SharedKeys.v21740, maskMove85), (EN.Certificate.SharedKeys.v22366, maskMove98), (EN.Certificate.SharedKeys.v22453, maskMove87), (EN.Certificate.SharedKeys.v22366, maskMove11), (EN.Certificate.SharedKeys.v22453, maskMove12), (EN.Certificate.SharedKeys.v24414, maskMove15), (EN.Certificate.SharedKeys.v24438, maskMove16), (EN.Certificate.SharedKeys.v24565, maskMove36), (EN.Certificate.SharedKeys.v24603, maskMove37), (EN.Certificate.SharedKeys.v24989, maskMove40), (EN.Certificate.SharedKeys.v25027, maskMove41), (EN.Certificate.SharedKeys.v24989, maskMove19), (EN.Certificate.SharedKeys.v25027, maskMove20), (EN.Certificate.SharedKeys.v25482, maskMove23), (EN.Certificate.SharedKeys.v25540, maskMove24), (EN.Certificate.SharedKeys.v25247, maskMove44), (EN.Certificate.SharedKeys.v25287, maskMove45), (EN.Certificate.SharedKeys.v25490, maskMove48), (EN.Certificate.SharedKeys.v25548, maskMove49), (EN.Certificate.SharedKeys.v25490, maskMove27), (EN.Certificate.SharedKeys.v25548, maskMove28), (EN.Certificate.SharedKeys.v25588, maskMove31), (EN.Certificate.SharedKeys.v25607, maskMove32)]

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
  replayPatternAt 4 ⟨671, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-837081) 67108864, #[(⟨6, 671, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 41953, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42047, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42111, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42109, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42111, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42238, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 42239, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 42430, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42495, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42430, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42495, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43006, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04864, maskMove33), (EN.Certificate.SharedKeys.v24141, maskMove34), (EN.Certificate.SharedKeys.v24457, maskMove89), (EN.Certificate.SharedKeys.v24565, maskMove36), (EN.Certificate.SharedKeys.v24603, maskMove37), (EN.Certificate.SharedKeys.v24571, maskMove38), (EN.Certificate.SharedKeys.v24609, maskMove39), (EN.Certificate.SharedKeys.v24989, maskMove40), (EN.Certificate.SharedKeys.v25027, maskMove41), (EN.Certificate.SharedKeys.v24571, maskMove17), (EN.Certificate.SharedKeys.v24609, maskMove90), (EN.Certificate.SharedKeys.v24989, maskMove19), (EN.Certificate.SharedKeys.v25027, maskMove20), (EN.Certificate.SharedKeys.v25240, maskMove21), (EN.Certificate.SharedKeys.v25280, maskMove22), (EN.Certificate.SharedKeys.v25482, maskMove23), (EN.Certificate.SharedKeys.v25540, maskMove24), (EN.Certificate.SharedKeys.v24565, maskMove42), (EN.Certificate.SharedKeys.v24603, maskMove91), (EN.Certificate.SharedKeys.v25247, maskMove44), (EN.Certificate.SharedKeys.v25287, maskMove45), (EN.Certificate.SharedKeys.v24989, maskMove102), (EN.Certificate.SharedKeys.v25027, maskMove92), (EN.Certificate.SharedKeys.v25490, maskMove48), (EN.Certificate.SharedKeys.v25548, maskMove49), (EN.Certificate.SharedKeys.v24989, maskMove103), (EN.Certificate.SharedKeys.v25027, maskMove93), (EN.Certificate.SharedKeys.v25490, maskMove27), (EN.Certificate.SharedKeys.v25548, maskMove28), (EN.Certificate.SharedKeys.v25482, maskMove29), (EN.Certificate.SharedKeys.v25540, maskMove30), (EN.Certificate.SharedKeys.v25588, maskMove31), (EN.Certificate.SharedKeys.v25607, maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex5 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨671, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-35585) 67108864, #[(⟨6, 671, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39487, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42047, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42431, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42495, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42495, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04873, maskMove33), (EN.Certificate.SharedKeys.v16206, maskMove80), (EN.Certificate.SharedKeys.v16837, maskMove81), (EN.Certificate.SharedKeys.v16843, maskMove82), (EN.Certificate.SharedKeys.v18348, maskMove83), (EN.Certificate.SharedKeys.v16843, maskMove2), (EN.Certificate.SharedKeys.v18348, maskMove4), (EN.Certificate.SharedKeys.v21736, maskMove6), (EN.Certificate.SharedKeys.v22439, maskMove8), (EN.Certificate.SharedKeys.v16848, maskMove84), (EN.Certificate.SharedKeys.v21741, maskMove85), (EN.Certificate.SharedKeys.v18360, maskMove104), (EN.Certificate.SharedKeys.v22455, maskMove87), (EN.Certificate.SharedKeys.v18360, maskMove10), (EN.Certificate.SharedKeys.v22455, maskMove12), (EN.Certificate.SharedKeys.v22462, maskMove14), (EN.Certificate.SharedKeys.v24439, maskMove16), (EN.Certificate.SharedKeys.v24456, maskMove105), (EN.Certificate.SharedKeys.v24602, maskMove37), (EN.Certificate.SharedKeys.v24610, maskMove39), (EN.Certificate.SharedKeys.v25028, maskMove41), (EN.Certificate.SharedKeys.v24610, maskMove90), (EN.Certificate.SharedKeys.v25028, maskMove20), (EN.Certificate.SharedKeys.v25281, maskMove22), (EN.Certificate.SharedKeys.v25541, maskMove24), (EN.Certificate.SharedKeys.v24615, maskMove91), (EN.Certificate.SharedKeys.v25288, maskMove45), (EN.Certificate.SharedKeys.v25036, maskMove47), (EN.Certificate.SharedKeys.v25550, maskMove49), (EN.Certificate.SharedKeys.v25036, maskMove26), (EN.Certificate.SharedKeys.v25550, maskMove28), (EN.Certificate.SharedKeys.v25558, maskMove30), (EN.Certificate.SharedKeys.v25608, maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨671, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-266899) 67108864, #[(⟨6, 671, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39549, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 41982, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42495, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43006, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04872, maskMove33), (EN.Certificate.SharedKeys.v16747, maskMove95), (EN.Certificate.SharedKeys.v16837, maskMove81), (EN.Certificate.SharedKeys.v18256, maskMove96), (EN.Certificate.SharedKeys.v18348, maskMove83), (EN.Certificate.SharedKeys.v18256, maskMove3), (EN.Certificate.SharedKeys.v18348, maskMove4), (EN.Certificate.SharedKeys.v22360, maskMove7), (EN.Certificate.SharedKeys.v22439, maskMove8), (EN.Certificate.SharedKeys.v21717, maskMove97), (EN.Certificate.SharedKeys.v21741, maskMove85), (EN.Certificate.SharedKeys.v22368, maskMove98), (EN.Certificate.SharedKeys.v22455, maskMove87), (EN.Certificate.SharedKeys.v22368, maskMove11), (EN.Certificate.SharedKeys.v22455, maskMove12), (EN.Certificate.SharedKeys.v24415, maskMove15), (EN.Certificate.SharedKeys.v24439, maskMove16), (EN.Certificate.SharedKeys.v24564, maskMove36), (EN.Certificate.SharedKeys.v24602, maskMove37), (EN.Certificate.SharedKeys.v24990, maskMove40), (EN.Certificate.SharedKeys.v25028, maskMove41), (EN.Certificate.SharedKeys.v24990, maskMove19), (EN.Certificate.SharedKeys.v25028, maskMove20), (EN.Certificate.SharedKeys.v25483, maskMove23), (EN.Certificate.SharedKeys.v25541, maskMove24), (EN.Certificate.SharedKeys.v25248, maskMove44), (EN.Certificate.SharedKeys.v25288, maskMove45), (EN.Certificate.SharedKeys.v25492, maskMove48), (EN.Certificate.SharedKeys.v25550, maskMove49), (EN.Certificate.SharedKeys.v25492, maskMove27), (EN.Certificate.SharedKeys.v25550, maskMove28), (EN.Certificate.SharedKeys.v25589, maskMove31), (EN.Certificate.SharedKeys.v25608, maskMove32)]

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
  replayPatternAt 4 ⟨671, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (18959) 1048576, #[(⟨6, 671, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2863, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43006, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04871, maskMove99), (EN.Certificate.SharedKeys.v16754, maskMove100), (EN.Certificate.SharedKeys.v16843, maskMove82), (EN.Certificate.SharedKeys.v18256, maskMove96), (EN.Certificate.SharedKeys.v18348, maskMove83), (EN.Certificate.SharedKeys.v21711, maskMove5), (EN.Certificate.SharedKeys.v21736, maskMove6), (EN.Certificate.SharedKeys.v22360, maskMove7), (EN.Certificate.SharedKeys.v22439, maskMove8), (EN.Certificate.SharedKeys.v18263, maskMove106), (EN.Certificate.SharedKeys.v18360, maskMove104), (EN.Certificate.SharedKeys.v22368, maskMove98), (EN.Certificate.SharedKeys.v22455, maskMove87), (EN.Certificate.SharedKeys.v22375, maskMove13), (EN.Certificate.SharedKeys.v22462, maskMove14), (EN.Certificate.SharedKeys.v24415, maskMove15), (EN.Certificate.SharedKeys.v24439, maskMove16), (EN.Certificate.SharedKeys.v24572, maskMove38), (EN.Certificate.SharedKeys.v24610, maskMove39), (EN.Certificate.SharedKeys.v24990, maskMove40), (EN.Certificate.SharedKeys.v25028, maskMove41), (EN.Certificate.SharedKeys.v25241, maskMove21), (EN.Certificate.SharedKeys.v25281, maskMove22), (EN.Certificate.SharedKeys.v25483, maskMove23), (EN.Certificate.SharedKeys.v25541, maskMove24), (EN.Certificate.SharedKeys.v24998, maskMove46), (EN.Certificate.SharedKeys.v25036, maskMove47), (EN.Certificate.SharedKeys.v25492, maskMove48), (EN.Certificate.SharedKeys.v25550, maskMove49), (EN.Certificate.SharedKeys.v25500, maskMove29), (EN.Certificate.SharedKeys.v25558, maskMove30), (EN.Certificate.SharedKeys.v25589, maskMove31), (EN.Certificate.SharedKeys.v25608, maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04320
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows04336

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 4
  source := 671
  destination := 671
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 5
  source := 18719
  destination := 2863
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 18751
  destination := 2879
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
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
  source := 149791
  destination := 39479
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 149823
  destination := 39487
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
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
  source := 543007
  destination := 6843
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 543039
  destination := 6847
  witness := ⟨#[0, 4, 1, 5, 2, 6, 3], #[0, 2, 4, 6, 1, 3, 5]⟩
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
  source := 674079
  destination := 39549
  witness := ⟨#[0, 5, 3, 4, 1, 6, 2], #[0, 4, 6, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 674111
  destination := 39551
  witness := ⟨#[0, 5, 3, 4, 1, 6, 2], #[0, 4, 6, 2, 3, 1, 5]⟩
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
  source := 1067295
  destination := 42109
  witness := ⟨#[0, 3, 1, 6, 4, 5, 2], #[0, 2, 6, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1067327
  destination := 42111
  witness := ⟨#[0, 3, 1, 6, 4, 5, 2], #[0, 2, 6, 1, 4, 5, 3]⟩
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
  source := 1198367
  destination := 42430
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1198399
  destination := 42431
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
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
  source := 1591583
  destination := 42238
  witness := ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1591615
  destination := 42239
  witness := ⟨#[0, 4, 2, 5, 3, 6, 1], #[0, 6, 2, 4, 1, 3, 5]⟩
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
  source := 1722655
  destination := 42494
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1722687
  destination := 42495
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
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
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 526623
  destination := 2863
  witness := ⟨#[0, 4, 2, 3, 1, 6, 5], #[0, 4, 2, 3, 1, 6, 5]⟩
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
  source := 527647
  destination := 39479
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 527679
  destination := 39487
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 657695
  destination := 6843
  witness := ⟨#[0, 4, 5, 1, 2, 6, 3], #[0, 3, 4, 6, 1, 2, 5]⟩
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
  source := 658719
  destination := 39549
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 658751
  destination := 39551
  witness := ⟨#[0, 3, 5, 1, 4, 6, 2], #[0, 3, 6, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1575199
  destination := 42109
  witness := ⟨#[0, 6, 3, 4, 1, 5, 2], #[0, 4, 6, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1575231
  destination := 42111
  witness := ⟨#[0, 6, 3, 4, 1, 5, 2], #[0, 4, 6, 2, 3, 5, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1576223
  destination := 42430
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1576255
  destination := 42431
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1706271
  destination := 42238
  witness := ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1706303
  destination := 42239
  witness := ⟨#[0, 4, 5, 2, 3, 6, 1], #[0, 6, 3, 4, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1707295
  destination := 42494
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1707327
  destination := 42495
  witness := ⟨#[0, 3, 5, 2, 4, 6, 1], #[0, 6, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1050911
  destination := 41953
  witness := ⟨#[1, 2, 3, 4, 5, 0, 6], #[5, 0, 1, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1050943
  destination := 42047
  witness := ⟨#[0, 2, 3, 4, 5, 1, 6], #[0, 5, 1, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1051935
  destination := 42109
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1051967
  destination := 42111
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1181983
  destination := 42109
  witness := ⟨#[0, 3, 6, 1, 4, 5, 2], #[0, 3, 6, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1182015
  destination := 42111
  witness := ⟨#[0, 3, 6, 1, 4, 5, 2], #[0, 3, 6, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1183007
  destination := 42238
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1183039
  destination := 42239
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 3
  source := 207
  destination := 207
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 927
  destination := 927
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 2719
  destination := 927
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 2975
  destination := 1887
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 8863
  destination := 927
  witness := ⟨#[0, 2, 4, 1, 3, 5], #[0, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 9119
  destination := 1887
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 10911
  destination := 5919
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 11167
  destination := 5951
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 17055
  destination := 927
  witness := ⟨#[0, 4, 2, 3, 1, 5], #[0, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 17311
  destination := 5919
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 19103
  destination := 1887
  witness := ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 19359
  destination := 5951
  witness := ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 25247
  destination := 1887
  witness := ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 25503
  destination := 5951
  witness := ⟨#[0, 3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 27295
  destination := 5951
  witness := ⟨#[0, 5, 3, 4, 1, 2], #[0, 4, 5, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 27551
  destination := 6655
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 911
  destination := 761
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 2959
  destination := 1883
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 9103
  destination := 1883
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 11151
  destination := 5949
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 17295
  destination := 5911
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 19343
  destination := 5949
  witness := ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 25487
  destination := 5949
  witness := ⟨#[0, 3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 27535
  destination := 6654
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 3
  source := 207
  destination := 207
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 2703
  destination := 761
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 10895
  destination := 5911
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 19087
  destination := 1883
  witness := ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 27279
  destination := 5949
  witness := ⟨#[0, 5, 3, 4, 1, 2], #[0, 4, 5, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 17039
  destination := 761
  witness := ⟨#[1, 4, 2, 3, 0, 5], #[4, 0, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 25231
  destination := 1883
  witness := ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩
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
  source := 3391
  destination := 2879
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 133439
  destination := 2879
  witness := ⟨#[0, 2, 4, 1, 3, 6, 5], #[0, 3, 1, 4, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 134463
  destination := 6847
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 1050943
  destination := 42047
  witness := ⟨#[0, 1, 3, 4, 6, 2, 5], #[0, 1, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 1575231
  destination := 42111
  witness := ⟨#[0, 5, 3, 4, 2, 6, 1], #[0, 6, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 3359
  destination := 2863
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 134431
  destination := 6843
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨671, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (18959) 1048576, #[(⟨6, 671, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2863, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43006, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04871, maskMove0), (EN.Certificate.SharedKeys.v16754, maskMove1), (EN.Certificate.SharedKeys.v16843, maskMove2), (EN.Certificate.SharedKeys.v18256, maskMove3), (EN.Certificate.SharedKeys.v18348, maskMove4), (EN.Certificate.SharedKeys.v21711, maskMove5), (EN.Certificate.SharedKeys.v21736, maskMove6), (EN.Certificate.SharedKeys.v22360, maskMove7), (EN.Certificate.SharedKeys.v22439, maskMove8), (EN.Certificate.SharedKeys.v18263, maskMove9), (EN.Certificate.SharedKeys.v18360, maskMove10), (EN.Certificate.SharedKeys.v22368, maskMove11), (EN.Certificate.SharedKeys.v22455, maskMove12), (EN.Certificate.SharedKeys.v22375, maskMove13), (EN.Certificate.SharedKeys.v22462, maskMove14), (EN.Certificate.SharedKeys.v24415, maskMove15), (EN.Certificate.SharedKeys.v24439, maskMove16), (EN.Certificate.SharedKeys.v24572, maskMove17), (EN.Certificate.SharedKeys.v24610, maskMove18), (EN.Certificate.SharedKeys.v24990, maskMove19), (EN.Certificate.SharedKeys.v25028, maskMove20), (EN.Certificate.SharedKeys.v25241, maskMove21), (EN.Certificate.SharedKeys.v25281, maskMove22), (EN.Certificate.SharedKeys.v25483, maskMove23), (EN.Certificate.SharedKeys.v25541, maskMove24), (EN.Certificate.SharedKeys.v24998, maskMove25), (EN.Certificate.SharedKeys.v25036, maskMove26), (EN.Certificate.SharedKeys.v25492, maskMove27), (EN.Certificate.SharedKeys.v25550, maskMove28), (EN.Certificate.SharedKeys.v25500, maskMove29), (EN.Certificate.SharedKeys.v25558, maskMove30), (EN.Certificate.SharedKeys.v25589, maskMove31), (EN.Certificate.SharedKeys.v25608, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨671, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-640629) 33554432, #[(⟨6, 671, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2863, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39549, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39549, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42495, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43006, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04870, maskMove33), (EN.Certificate.SharedKeys.v16759, maskMove34), (EN.Certificate.SharedKeys.v16848, maskMove35), (EN.Certificate.SharedKeys.v21717, maskMove36), (EN.Certificate.SharedKeys.v21741, maskMove37), (EN.Certificate.SharedKeys.v18263, maskMove9), (EN.Certificate.SharedKeys.v18360, maskMove10), (EN.Certificate.SharedKeys.v22368, maskMove11), (EN.Certificate.SharedKeys.v22455, maskMove12), (EN.Certificate.SharedKeys.v18263, maskMove38), (EN.Certificate.SharedKeys.v18360, maskMove39), (EN.Certificate.SharedKeys.v22368, maskMove40), (EN.Certificate.SharedKeys.v22455, maskMove41), (EN.Certificate.SharedKeys.v22375, maskMove13), (EN.Certificate.SharedKeys.v22462, maskMove14), (EN.Certificate.SharedKeys.v24415, maskMove15), (EN.Certificate.SharedKeys.v24439, maskMove16), (EN.Certificate.SharedKeys.v24579, maskMove42), (EN.Certificate.SharedKeys.v24615, maskMove43), (EN.Certificate.SharedKeys.v25248, maskMove44), (EN.Certificate.SharedKeys.v25288, maskMove45), (EN.Certificate.SharedKeys.v24998, maskMove25), (EN.Certificate.SharedKeys.v25036, maskMove26), (EN.Certificate.SharedKeys.v25492, maskMove27), (EN.Certificate.SharedKeys.v25550, maskMove28), (EN.Certificate.SharedKeys.v24998, maskMove46), (EN.Certificate.SharedKeys.v25036, maskMove47), (EN.Certificate.SharedKeys.v25492, maskMove48), (EN.Certificate.SharedKeys.v25550, maskMove49), (EN.Certificate.SharedKeys.v25500, maskMove29), (EN.Certificate.SharedKeys.v25558, maskMove30), (EN.Certificate.SharedKeys.v25589, maskMove31), (EN.Certificate.SharedKeys.v25608, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex4 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨671, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-121827) 33554432, #[(⟨6, 671, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 41953, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42047, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42111, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42238, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42430, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42495, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43006, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04869, maskMove33), (EN.Certificate.SharedKeys.v24134, maskMove50), (EN.Certificate.SharedKeys.v24456, maskMove51), (EN.Certificate.SharedKeys.v24564, maskMove52), (EN.Certificate.SharedKeys.v24602, maskMove53), (EN.Certificate.SharedKeys.v24572, maskMove17), (EN.Certificate.SharedKeys.v24610, maskMove18), (EN.Certificate.SharedKeys.v24990, maskMove19), (EN.Certificate.SharedKeys.v25028, maskMove20), (EN.Certificate.SharedKeys.v24572, maskMove54), (EN.Certificate.SharedKeys.v24610, maskMove55), (EN.Certificate.SharedKeys.v24990, maskMove56), (EN.Certificate.SharedKeys.v25028, maskMove57), (EN.Certificate.SharedKeys.v25241, maskMove21), (EN.Certificate.SharedKeys.v25281, maskMove22), (EN.Certificate.SharedKeys.v25483, maskMove23), (EN.Certificate.SharedKeys.v25541, maskMove24), (EN.Certificate.SharedKeys.v24579, maskMove42), (EN.Certificate.SharedKeys.v24615, maskMove43), (EN.Certificate.SharedKeys.v25248, maskMove44), (EN.Certificate.SharedKeys.v25288, maskMove45), (EN.Certificate.SharedKeys.v24998, maskMove25), (EN.Certificate.SharedKeys.v25036, maskMove26), (EN.Certificate.SharedKeys.v25492, maskMove27), (EN.Certificate.SharedKeys.v25550, maskMove28), (EN.Certificate.SharedKeys.v24998, maskMove46), (EN.Certificate.SharedKeys.v25036, maskMove47), (EN.Certificate.SharedKeys.v25492, maskMove48), (EN.Certificate.SharedKeys.v25550, maskMove49), (EN.Certificate.SharedKeys.v25500, maskMove29), (EN.Certificate.SharedKeys.v25558, maskMove30), (EN.Certificate.SharedKeys.v25589, maskMove31), (EN.Certificate.SharedKeys.v25608, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex5 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (1, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-164919) 33554432, #[(⟨5, 207, 0, 6, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 6, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5919, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 11, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02476, maskMove58), (EN.Certificate.SharedKeys.v04879, maskMove33), (EN.Certificate.SharedKeys.v07319, maskMove59), (EN.Certificate.SharedKeys.v07355, maskMove60), (EN.Certificate.SharedKeys.v10097, maskMove61), (EN.Certificate.SharedKeys.v07355, maskMove62), (EN.Certificate.SharedKeys.v10097, maskMove63), (EN.Certificate.SharedKeys.v12464, maskMove64), (EN.Certificate.SharedKeys.v13175, maskMove65), (EN.Certificate.SharedKeys.v07372, maskMove66), (EN.Certificate.SharedKeys.v12491, maskMove67), (EN.Certificate.SharedKeys.v10177, maskMove68), (EN.Certificate.SharedKeys.v13287, maskMove69), (EN.Certificate.SharedKeys.v10177, maskMove70), (EN.Certificate.SharedKeys.v13287, maskMove71), (EN.Certificate.SharedKeys.v13305, maskMove72), (EN.Certificate.SharedKeys.v14586, maskMove73)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (1, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-419271) 33554432, #[(⟨5, 207, 0, 6, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 6, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6654, 1, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 11, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02475, maskMove58), (EN.Certificate.SharedKeys.v06079, maskMove74), (EN.Certificate.SharedKeys.v07319, maskMove59), (EN.Certificate.SharedKeys.v09651, maskMove75), (EN.Certificate.SharedKeys.v10097, maskMove61), (EN.Certificate.SharedKeys.v09651, maskMove76), (EN.Certificate.SharedKeys.v10097, maskMove63), (EN.Certificate.SharedKeys.v12860, maskMove77), (EN.Certificate.SharedKeys.v13175, maskMove65), (EN.Certificate.SharedKeys.v12394, maskMove78), (EN.Certificate.SharedKeys.v12491, maskMove67), (EN.Certificate.SharedKeys.v12928, maskMove79), (EN.Certificate.SharedKeys.v13287, maskMove69), (EN.Certificate.SharedKeys.v12928, maskMove80), (EN.Certificate.SharedKeys.v13287, maskMove71), (EN.Certificate.SharedKeys.v14525, maskMove81), (EN.Certificate.SharedKeys.v14586, maskMove73)]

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
  replayPatternAt 3 ⟨207, (0, 1), (1, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-1061331) 67108864, #[(⟨5, 207, 0, 6, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 6, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 761, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 11, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02474, maskMove82), (EN.Certificate.SharedKeys.v06187, maskMove83), (EN.Certificate.SharedKeys.v07355, maskMove60), (EN.Certificate.SharedKeys.v09651, maskMove75), (EN.Certificate.SharedKeys.v10097, maskMove61), (EN.Certificate.SharedKeys.v12358, maskMove84), (EN.Certificate.SharedKeys.v12464, maskMove64), (EN.Certificate.SharedKeys.v12860, maskMove77), (EN.Certificate.SharedKeys.v13175, maskMove65), (EN.Certificate.SharedKeys.v09705, maskMove85), (EN.Certificate.SharedKeys.v10177, maskMove68), (EN.Certificate.SharedKeys.v12928, maskMove79), (EN.Certificate.SharedKeys.v13287, maskMove69), (EN.Certificate.SharedKeys.v12946, maskMove86), (EN.Certificate.SharedKeys.v13305, maskMove72), (EN.Certificate.SharedKeys.v14525, maskMove81), (EN.Certificate.SharedKeys.v14586, maskMove73)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1061331) 67108864, #[(⟨5, 207, 0, 6, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 6, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 761, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 11, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (1, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-647011) 67108864, #[(⟨5, 207, 0, 6, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 6, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 761, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 3, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6654, 1, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 11, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02473, maskMove58), (EN.Certificate.SharedKeys.v06129, maskMove87), (EN.Certificate.SharedKeys.v07372, maskMove66), (EN.Certificate.SharedKeys.v12394, maskMove78), (EN.Certificate.SharedKeys.v12491, maskMove67), (EN.Certificate.SharedKeys.v09705, maskMove85), (EN.Certificate.SharedKeys.v10177, maskMove68), (EN.Certificate.SharedKeys.v12928, maskMove79), (EN.Certificate.SharedKeys.v13287, maskMove69), (EN.Certificate.SharedKeys.v09705, maskMove88), (EN.Certificate.SharedKeys.v10177, maskMove70), (EN.Certificate.SharedKeys.v12928, maskMove80), (EN.Certificate.SharedKeys.v13287, maskMove71), (EN.Certificate.SharedKeys.v12946, maskMove86), (EN.Certificate.SharedKeys.v13305, maskMove72), (EN.Certificate.SharedKeys.v14525, maskMove81), (EN.Certificate.SharedKeys.v14586, maskMove73)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex4 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨671, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-1214313) 67108864, #[(⟨6, 671, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2367, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39487, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42047, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42431, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42495, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42495, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04879, maskMove33), (EN.Certificate.SharedKeys.v16207, maskMove89), (EN.Certificate.SharedKeys.v16838, maskMove90), (EN.Certificate.SharedKeys.v16845, maskMove2), (EN.Certificate.SharedKeys.v18350, maskMove4), (EN.Certificate.SharedKeys.v16845, maskMove91), (EN.Certificate.SharedKeys.v18350, maskMove92), (EN.Certificate.SharedKeys.v21737, maskMove6), (EN.Certificate.SharedKeys.v22441, maskMove8), (EN.Certificate.SharedKeys.v16849, maskMove35), (EN.Certificate.SharedKeys.v21743, maskMove37), (EN.Certificate.SharedKeys.v18364, maskMove10), (EN.Certificate.SharedKeys.v22460, maskMove12), (EN.Certificate.SharedKeys.v18364, maskMove39), (EN.Certificate.SharedKeys.v22460, maskMove41), (EN.Certificate.SharedKeys.v22464, maskMove14), (EN.Certificate.SharedKeys.v24443, maskMove16), (EN.Certificate.SharedKeys.v24458, maskMove93), (EN.Certificate.SharedKeys.v24605, maskMove53), (EN.Certificate.SharedKeys.v24613, maskMove18), (EN.Certificate.SharedKeys.v25032, maskMove20), (EN.Certificate.SharedKeys.v24613, maskMove55), (EN.Certificate.SharedKeys.v25032, maskMove57), (EN.Certificate.SharedKeys.v25284, maskMove22), (EN.Certificate.SharedKeys.v25545, maskMove24), (EN.Certificate.SharedKeys.v24618, maskMove94), (EN.Certificate.SharedKeys.v25293, maskMove45), (EN.Certificate.SharedKeys.v25041, maskMove26), (EN.Certificate.SharedKeys.v25556, maskMove28), (EN.Certificate.SharedKeys.v25041, maskMove47), (EN.Certificate.SharedKeys.v25556, maskMove49), (EN.Certificate.SharedKeys.v25562, maskMove30), (EN.Certificate.SharedKeys.v25613, maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨671, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (52991) 33554432, #[(⟨6, 671, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39549, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 41982, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42495, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43006, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04878, maskMove33), (EN.Certificate.SharedKeys.v16748, maskMove95), (EN.Certificate.SharedKeys.v16838, maskMove90), (EN.Certificate.SharedKeys.v18258, maskMove3), (EN.Certificate.SharedKeys.v18350, maskMove4), (EN.Certificate.SharedKeys.v18258, maskMove96), (EN.Certificate.SharedKeys.v18350, maskMove92), (EN.Certificate.SharedKeys.v22362, maskMove7), (EN.Certificate.SharedKeys.v22441, maskMove8), (EN.Certificate.SharedKeys.v21719, maskMove36), (EN.Certificate.SharedKeys.v21743, maskMove37), (EN.Certificate.SharedKeys.v22373, maskMove11), (EN.Certificate.SharedKeys.v22460, maskMove12), (EN.Certificate.SharedKeys.v22373, maskMove40), (EN.Certificate.SharedKeys.v22460, maskMove41), (EN.Certificate.SharedKeys.v24419, maskMove15), (EN.Certificate.SharedKeys.v24443, maskMove16), (EN.Certificate.SharedKeys.v24567, maskMove52), (EN.Certificate.SharedKeys.v24605, maskMove53), (EN.Certificate.SharedKeys.v24994, maskMove19), (EN.Certificate.SharedKeys.v25032, maskMove20), (EN.Certificate.SharedKeys.v24994, maskMove56), (EN.Certificate.SharedKeys.v25032, maskMove57), (EN.Certificate.SharedKeys.v25487, maskMove23), (EN.Certificate.SharedKeys.v25545, maskMove24), (EN.Certificate.SharedKeys.v25253, maskMove44), (EN.Certificate.SharedKeys.v25293, maskMove45), (EN.Certificate.SharedKeys.v25498, maskMove27), (EN.Certificate.SharedKeys.v25556, maskMove28), (EN.Certificate.SharedKeys.v25498, maskMove48), (EN.Certificate.SharedKeys.v25556, maskMove49), (EN.Certificate.SharedKeys.v25594, maskMove31), (EN.Certificate.SharedKeys.v25613, maskMove32)]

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
  replayPatternAt 4 ⟨671, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (265991) 67108864, #[(⟨6, 671, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2863, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43006, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04877, maskMove0), (EN.Certificate.SharedKeys.v16757, maskMove1), (EN.Certificate.SharedKeys.v16845, maskMove2), (EN.Certificate.SharedKeys.v18258, maskMove3), (EN.Certificate.SharedKeys.v18350, maskMove4), (EN.Certificate.SharedKeys.v21712, maskMove5), (EN.Certificate.SharedKeys.v21737, maskMove6), (EN.Certificate.SharedKeys.v22362, maskMove7), (EN.Certificate.SharedKeys.v22441, maskMove8), (EN.Certificate.SharedKeys.v18267, maskMove9), (EN.Certificate.SharedKeys.v18364, maskMove10), (EN.Certificate.SharedKeys.v22373, maskMove11), (EN.Certificate.SharedKeys.v22460, maskMove12), (EN.Certificate.SharedKeys.v22377, maskMove13), (EN.Certificate.SharedKeys.v22464, maskMove14), (EN.Certificate.SharedKeys.v24419, maskMove15), (EN.Certificate.SharedKeys.v24443, maskMove16), (EN.Certificate.SharedKeys.v24577, maskMove17), (EN.Certificate.SharedKeys.v24613, maskMove18), (EN.Certificate.SharedKeys.v24994, maskMove19), (EN.Certificate.SharedKeys.v25032, maskMove20), (EN.Certificate.SharedKeys.v25244, maskMove21), (EN.Certificate.SharedKeys.v25284, maskMove22), (EN.Certificate.SharedKeys.v25487, maskMove23), (EN.Certificate.SharedKeys.v25545, maskMove24), (EN.Certificate.SharedKeys.v25003, maskMove25), (EN.Certificate.SharedKeys.v25041, maskMove26), (EN.Certificate.SharedKeys.v25498, maskMove27), (EN.Certificate.SharedKeys.v25556, maskMove28), (EN.Certificate.SharedKeys.v25504, maskMove29), (EN.Certificate.SharedKeys.v25562, maskMove30), (EN.Certificate.SharedKeys.v25594, maskMove31), (EN.Certificate.SharedKeys.v25613, maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (265991) 67108864, #[(⟨6, 671, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2863, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6847, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42239, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43006, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨671, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-67259) 33554432, #[(⟨6, 671, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 2863, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2879, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39487, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6843, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6847, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39549, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39551, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39549, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42495, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43006, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04876, maskMove33), (EN.Certificate.SharedKeys.v16760, maskMove34), (EN.Certificate.SharedKeys.v16849, maskMove35), (EN.Certificate.SharedKeys.v21719, maskMove36), (EN.Certificate.SharedKeys.v21743, maskMove37), (EN.Certificate.SharedKeys.v18267, maskMove9), (EN.Certificate.SharedKeys.v18364, maskMove10), (EN.Certificate.SharedKeys.v22373, maskMove11), (EN.Certificate.SharedKeys.v22460, maskMove12), (EN.Certificate.SharedKeys.v18267, maskMove38), (EN.Certificate.SharedKeys.v18364, maskMove39), (EN.Certificate.SharedKeys.v22373, maskMove40), (EN.Certificate.SharedKeys.v22460, maskMove41), (EN.Certificate.SharedKeys.v22377, maskMove13), (EN.Certificate.SharedKeys.v22464, maskMove14), (EN.Certificate.SharedKeys.v24419, maskMove15), (EN.Certificate.SharedKeys.v24443, maskMove16), (EN.Certificate.SharedKeys.v24586, maskMove42), (EN.Certificate.SharedKeys.v24618, maskMove94), (EN.Certificate.SharedKeys.v25253, maskMove44), (EN.Certificate.SharedKeys.v25293, maskMove45), (EN.Certificate.SharedKeys.v25003, maskMove25), (EN.Certificate.SharedKeys.v25041, maskMove26), (EN.Certificate.SharedKeys.v25498, maskMove27), (EN.Certificate.SharedKeys.v25556, maskMove28), (EN.Certificate.SharedKeys.v25003, maskMove46), (EN.Certificate.SharedKeys.v25041, maskMove47), (EN.Certificate.SharedKeys.v25498, maskMove48), (EN.Certificate.SharedKeys.v25556, maskMove49), (EN.Certificate.SharedKeys.v25504, maskMove29), (EN.Certificate.SharedKeys.v25562, maskMove30), (EN.Certificate.SharedKeys.v25594, maskMove31), (EN.Certificate.SharedKeys.v25613, maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex4 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨671, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-88163) 67108864, #[(⟨6, 671, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 671, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 41953, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42047, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42111, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42238, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42430, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42494, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42111, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42430, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42431, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42238, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42239, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42495, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42494, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43006, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04875, maskMove33), (EN.Certificate.SharedKeys.v24142, maskMove50), (EN.Certificate.SharedKeys.v24458, maskMove93), (EN.Certificate.SharedKeys.v24567, maskMove52), (EN.Certificate.SharedKeys.v24605, maskMove53), (EN.Certificate.SharedKeys.v24577, maskMove17), (EN.Certificate.SharedKeys.v24613, maskMove18), (EN.Certificate.SharedKeys.v24994, maskMove19), (EN.Certificate.SharedKeys.v25032, maskMove20), (EN.Certificate.SharedKeys.v24577, maskMove54), (EN.Certificate.SharedKeys.v24613, maskMove55), (EN.Certificate.SharedKeys.v24994, maskMove56), (EN.Certificate.SharedKeys.v25032, maskMove57), (EN.Certificate.SharedKeys.v25244, maskMove21), (EN.Certificate.SharedKeys.v25284, maskMove22), (EN.Certificate.SharedKeys.v25487, maskMove23), (EN.Certificate.SharedKeys.v25545, maskMove24), (EN.Certificate.SharedKeys.v24586, maskMove42), (EN.Certificate.SharedKeys.v24618, maskMove94), (EN.Certificate.SharedKeys.v25253, maskMove44), (EN.Certificate.SharedKeys.v25293, maskMove45), (EN.Certificate.SharedKeys.v25003, maskMove25), (EN.Certificate.SharedKeys.v25041, maskMove26), (EN.Certificate.SharedKeys.v25498, maskMove27), (EN.Certificate.SharedKeys.v25556, maskMove28), (EN.Certificate.SharedKeys.v25003, maskMove46), (EN.Certificate.SharedKeys.v25041, maskMove47), (EN.Certificate.SharedKeys.v25498, maskMove48), (EN.Certificate.SharedKeys.v25556, maskMove49), (EN.Certificate.SharedKeys.v25504, maskMove29), (EN.Certificate.SharedKeys.v25562, maskMove30), (EN.Certificate.SharedKeys.v25594, maskMove31), (EN.Certificate.SharedKeys.v25613, maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00671.vertex5 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-1060695) 67108864, #[(⟨5, 207, 0, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 671, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5919, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02492, maskMove58), (EN.Certificate.SharedKeys.v04885, maskMove33), (EN.Certificate.SharedKeys.v07324, maskMove59), (EN.Certificate.SharedKeys.v07349, maskMove60), (EN.Certificate.SharedKeys.v10111, maskMove61), (EN.Certificate.SharedKeys.v07349, maskMove62), (EN.Certificate.SharedKeys.v10111, maskMove63), (EN.Certificate.SharedKeys.v12470, maskMove64), (EN.Certificate.SharedKeys.v13188, maskMove65), (EN.Certificate.SharedKeys.v07384, maskMove66), (EN.Certificate.SharedKeys.v12485, maskMove67), (EN.Certificate.SharedKeys.v10163, maskMove68), (EN.Certificate.SharedKeys.v13266, maskMove69), (EN.Certificate.SharedKeys.v10163, maskMove70), (EN.Certificate.SharedKeys.v13266, maskMove71), (EN.Certificate.SharedKeys.v13318, maskMove72), (EN.Certificate.SharedKeys.v14592, maskMove73)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-2242431) 67108864, #[(⟨5, 207, 0, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 207, 0, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1887, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 0, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5951, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6654, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6655, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02491, maskMove58), (EN.Certificate.SharedKeys.v06104, maskMove74), (EN.Certificate.SharedKeys.v07324, maskMove59), (EN.Certificate.SharedKeys.v09665, maskMove75), (EN.Certificate.SharedKeys.v10111, maskMove61), (EN.Certificate.SharedKeys.v09665, maskMove76), (EN.Certificate.SharedKeys.v10111, maskMove63), (EN.Certificate.SharedKeys.v12873, maskMove77), (EN.Certificate.SharedKeys.v13188, maskMove65), (EN.Certificate.SharedKeys.v12388, maskMove78), (EN.Certificate.SharedKeys.v12485, maskMove67), (EN.Certificate.SharedKeys.v12907, maskMove79), (EN.Certificate.SharedKeys.v13266, maskMove69), (EN.Certificate.SharedKeys.v12907, maskMove80), (EN.Certificate.SharedKeys.v13266, maskMove71), (EN.Certificate.SharedKeys.v14531, maskMove81), (EN.Certificate.SharedKeys.v14592, maskMove73)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows04336
end
