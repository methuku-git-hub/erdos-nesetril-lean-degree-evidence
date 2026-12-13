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
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P002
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
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P022
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P037
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import ENReplay.Keys.P043
public import ENReplay.Keys.P044
public import ENReplay.Keys.P045
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P048
public import ENReplay.Keys.P049

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows05568

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 3
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 4
  source := 8303
  destination := 695
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 8319
  destination := 703
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 4
  source := 8559
  destination := 763
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 4
  source := 8575
  destination := 767
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 4
  source := 10351
  destination := 1751
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 10367
  destination := 1759
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 4
  source := 10607
  destination := 1789
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 4
  source := 10623
  destination := 1791
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 4
  source := 24687
  destination := 1885
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 24703
  destination := 1887
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 24943
  destination := 1917
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 24959
  destination := 1919
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 4
  source := 26735
  destination := 2014
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 26751
  destination := 2015
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 4
  source := 26991
  destination := 2046
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 27007
  destination := 2047
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 4
  source := 367
  destination := 247
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 383
  destination := 255
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 2415
  destination := 763
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 2431
  destination := 767
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 16751
  destination := 957
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 16767
  destination := 959
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 18799
  destination := 1917
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 18815
  destination := 1919
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 2159
  destination := 695
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 2175
  destination := 703
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 18543
  destination := 1885
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 18559
  destination := 1887
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 16495
  destination := 923
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 16511
  destination := 927
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 4
  source := 695
  destination := 695
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 2423
  destination := 2423
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 3447
  destination := 2927
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 18807
  destination := 2939
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 19831
  destination := 6895
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 133495
  destination := 6831
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 134519
  destination := 7087
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 149879
  destination := 39535
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 150903
  destination := 39663
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 526711
  destination := 6845
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 527735
  destination := 39543
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 543095
  destination := 7101
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 544119
  destination := 39671
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 657783
  destination := 43823
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 658807
  destination := 43887
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 674167
  destination := 43895
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 675191
  destination := 44015
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1050999
  destination := 41955
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1052023
  destination := 41959
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1067383
  destination := 42223
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1068407
  destination := 44007
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1182071
  destination := 44009
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1183095
  destination := 44011
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1198455
  destination := 44463
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1199479
  destination := 44527
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1575287
  destination := 44343
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1576311
  destination := 44471
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1591671
  destination := 44407
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1592695
  destination := 44535
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1706359
  destination := 44537
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1707383
  destination := 44539
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1722743
  destination := 44541
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1723767
  destination := 44543
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 3415
  destination := 2547
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 19799
  destination := 6891
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 134487
  destination := 6893
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 150871
  destination := 39659
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 527703
  destination := 39539
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 544087
  destination := 39667
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 658775
  destination := 43885
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 675159
  destination := 44014
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1051991
  destination := 39542
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1068375
  destination := 43879
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1183063
  destination := 43893
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1199447
  destination := 44526
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1576279
  destination := 44470
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1592663
  destination := 44534
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1707351
  destination := 44538
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1723735
  destination := 44542
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 18775
  destination := 2923
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 149847
  destination := 39527
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 543063
  destination := 7093
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 674135
  destination := 43894
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 1067351
  destination := 42219
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1198423
  destination := 44462
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 1591639
  destination := 44406
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1722711
  destination := 44540
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 133463
  destination := 6823
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 657751
  destination := 43821
  witness := ⟨#[0, 3, 4, 1, 2, 6, 5], #[0, 3, 4, 1, 2, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 1182039
  destination := 43889
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 1706327
  destination := 44536
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 526679
  destination := 6830
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 1575255
  destination := 44342
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 1050967
  destination := 39526
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 3
  source := 119
  destination := 63
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 3
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 3
  source := 375
  destination := 223
  witness := ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 3
  source := 383
  destination := 255
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 3
  source := 631
  destination := 223
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 3
  source := 639
  destination := 255
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 3
  source := 887
  destination := 495
  witness := ⟨#[1, 0, 3, 4, 2], #[1, 0, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 3
  source := 895
  destination := 511
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 3
  source := 311
  destination := 187
  witness := ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 3
  source := 319
  destination := 223
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 3
  source := 823
  destination := 254
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 3
  source := 831
  destination := 495
  witness := ⟨#[0, 4, 1, 2, 3], #[0, 2, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 3
  source := 575
  destination := 223
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 3
  source := 567
  destination := 187
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 3
  source := 187
  destination := 187
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 4
  source := 2667
  destination := 695
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 4
  source := 2683
  destination := 763
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 4
  source := 2923
  destination := 955
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 4
  source := 2939
  destination := 1783
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove115 : CheckedMaskMove where
  level := 4
  source := 10859
  destination := 1781
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove116 : CheckedMaskMove where
  level := 4
  source := 10875
  destination := 1789
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove117 : CheckedMaskMove where
  level := 4
  source := 11115
  destination := 5875
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove118 : CheckedMaskMove where
  level := 4
  source := 11131
  destination := 5879
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove119 : CheckedMaskMove where
  level := 4
  source := 19051
  destination := 1885
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove120 : CheckedMaskMove where
  level := 4
  source := 19067
  destination := 5943
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove121 : CheckedMaskMove where
  level := 4
  source := 19307
  destination := 2013
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove122 : CheckedMaskMove where
  level := 4
  source := 19323
  destination := 6007
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove123 : CheckedMaskMove where
  level := 4
  source := 27243
  destination := 6010
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove124 : CheckedMaskMove where
  level := 4
  source := 27259
  destination := 6011
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove125 : CheckedMaskMove where
  level := 4
  source := 27499
  destination := 6014
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove126 : CheckedMaskMove where
  level := 4
  source := 27515
  destination := 6015
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove127 : CheckedMaskMove where
  level := 4
  source := 635
  destination := 635
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove128 : CheckedMaskMove where
  level := 4
  source := 891
  destination := 763
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove129 : CheckedMaskMove where
  level := 4
  source := 8827
  destination := 766
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove130 : CheckedMaskMove where
  level := 4
  source := 9083
  destination := 1789
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove131 : CheckedMaskMove where
  level := 4
  source := 17019
  destination := 5911
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove132 : CheckedMaskMove where
  level := 4
  source := 17275
  destination := 5943
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove133 : CheckedMaskMove where
  level := 4
  source := 25211
  destination := 5949
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove134 : CheckedMaskMove where
  level := 4
  source := 25467
  destination := 6011
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 4), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-9611539) 67108864, #[(⟨5, 63, 3, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 63, 3, 4, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 695, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 4, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1751, 4, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1759, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1791, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01641, maskMove0), (EN.Certificate.SharedKeys.v05365, maskMove1), (EN.Certificate.SharedKeys.v05794, maskMove2), (EN.Certificate.SharedKeys.v06575, maskMove3), (EN.Certificate.SharedKeys.v06957, maskMove4), (EN.Certificate.SharedKeys.v08428, maskMove5), (EN.Certificate.SharedKeys.v08520, maskMove6), (EN.Certificate.SharedKeys.v09286, maskMove7), (EN.Certificate.SharedKeys.v09451, maskMove8), (EN.Certificate.SharedKeys.v09928, maskMove9), (EN.Certificate.SharedKeys.v10160, maskMove10), (EN.Certificate.SharedKeys.v10561, maskMove11), (EN.Certificate.SharedKeys.v10854, maskMove12), (EN.Certificate.SharedKeys.v11191, maskMove13), (EN.Certificate.SharedKeys.v11416, maskMove14), (EN.Certificate.SharedKeys.v11590, maskMove15), (EN.Certificate.SharedKeys.v11745, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 4), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-413373) 67108864, #[(⟨5, 63, 3, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 63, 3, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 247, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 255, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 4, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1791, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 957, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 3, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 3, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01648, maskMove0), (EN.Certificate.SharedKeys.v04304, maskMove17), (EN.Certificate.SharedKeys.v04432, maskMove18), (EN.Certificate.SharedKeys.v06559, maskMove19), (EN.Certificate.SharedKeys.v06949, maskMove20), (EN.Certificate.SharedKeys.v06575, maskMove3), (EN.Certificate.SharedKeys.v06957, maskMove4), (EN.Certificate.SharedKeys.v09286, maskMove7), (EN.Certificate.SharedKeys.v09451, maskMove8), (EN.Certificate.SharedKeys.v07666, maskMove21), (EN.Certificate.SharedKeys.v07969, maskMove22), (EN.Certificate.SharedKeys.v10552, maskMove23), (EN.Certificate.SharedKeys.v10845, maskMove24), (EN.Certificate.SharedKeys.v10561, maskMove11), (EN.Certificate.SharedKeys.v10854, maskMove12), (EN.Certificate.SharedKeys.v11590, maskMove15), (EN.Certificate.SharedKeys.v11745, maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 4), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-711701) 16777216, #[(⟨5, 63, 3, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 63, 3, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 695, 4, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 4, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1759, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1791, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 3, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 3, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 3, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 3, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01644, maskMove0), (EN.Certificate.SharedKeys.v05349, maskMove25), (EN.Certificate.SharedKeys.v05787, maskMove26), (EN.Certificate.SharedKeys.v06559, maskMove19), (EN.Certificate.SharedKeys.v06949, maskMove20), (EN.Certificate.SharedKeys.v08428, maskMove5), (EN.Certificate.SharedKeys.v08520, maskMove6), (EN.Certificate.SharedKeys.v09286, maskMove7), (EN.Certificate.SharedKeys.v09451, maskMove8), (EN.Certificate.SharedKeys.v09919, maskMove27), (EN.Certificate.SharedKeys.v10151, maskMove28), (EN.Certificate.SharedKeys.v10552, maskMove23), (EN.Certificate.SharedKeys.v10845, maskMove24), (EN.Certificate.SharedKeys.v11191, maskMove13), (EN.Certificate.SharedKeys.v11416, maskMove14), (EN.Certificate.SharedKeys.v11590, maskMove15), (EN.Certificate.SharedKeys.v11745, maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨63, (0, 4), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-1609873) 67108864, #[(⟨5, 63, 3, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 63, 3, 4, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 923, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 927, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 3, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 3, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 3, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 3, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01640, maskMove0), (EN.Certificate.SharedKeys.v07143, maskMove29), (EN.Certificate.SharedKeys.v07344, maskMove30), (EN.Certificate.SharedKeys.v07666, maskMove21), (EN.Certificate.SharedKeys.v07969, maskMove22), (EN.Certificate.SharedKeys.v09919, maskMove27), (EN.Certificate.SharedKeys.v10151, maskMove28), (EN.Certificate.SharedKeys.v10552, maskMove23), (EN.Certificate.SharedKeys.v10845, maskMove24), (EN.Certificate.SharedKeys.v09928, maskMove9), (EN.Certificate.SharedKeys.v10160, maskMove10), (EN.Certificate.SharedKeys.v10561, maskMove11), (EN.Certificate.SharedKeys.v10854, maskMove12), (EN.Certificate.SharedKeys.v11191, maskMove13), (EN.Certificate.SharedKeys.v11416, maskMove14), (EN.Certificate.SharedKeys.v11590, maskMove15), (EN.Certificate.SharedKeys.v11745, maskMove16)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-89895) 1048576, #[(⟨6, 695, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05366, maskMove31), (EN.Certificate.SharedKeys.v16326, maskMove32), (EN.Certificate.SharedKeys.v17003, maskMove33), (EN.Certificate.SharedKeys.v17102, maskMove34), (EN.Certificate.SharedKeys.v18596, maskMove35), (EN.Certificate.SharedKeys.v18188, maskMove36), (EN.Certificate.SharedKeys.v18910, maskMove37), (EN.Certificate.SharedKeys.v22015, maskMove38), (EN.Certificate.SharedKeys.v22640, maskMove39), (EN.Certificate.SharedKeys.v18330, maskMove40), (EN.Certificate.SharedKeys.v22307, maskMove41), (EN.Certificate.SharedKeys.v19248, maskMove42), (EN.Certificate.SharedKeys.v22869, maskMove43), (EN.Certificate.SharedKeys.v25716, maskMove44), (EN.Certificate.SharedKeys.v25944, maskMove45), (EN.Certificate.SharedKeys.v26259, maskMove46), (EN.Certificate.SharedKeys.v26954, maskMove47), (EN.Certificate.SharedKeys.v24204, maskMove48), (EN.Certificate.SharedKeys.v24264, maskMove49), (EN.Certificate.SharedKeys.v24832, maskMove50), (EN.Certificate.SharedKeys.v26491, maskMove51), (EN.Certificate.SharedKeys.v26590, maskMove52), (EN.Certificate.SharedKeys.v26711, maskMove53), (EN.Certificate.SharedKeys.v28234, maskMove54), (EN.Certificate.SharedKeys.v28996, maskMove55), (EN.Certificate.SharedKeys.v27593, maskMove56), (EN.Certificate.SharedKeys.v28410, maskMove57), (EN.Certificate.SharedKeys.v27911, maskMove58), (EN.Certificate.SharedKeys.v29076, maskMove59), (EN.Certificate.SharedKeys.v29196, maskMove60), (EN.Certificate.SharedKeys.v29340, maskMove61), (EN.Certificate.SharedKeys.v29484, maskMove62), (EN.Certificate.SharedKeys.v29653, maskMove63)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-37079) 33554432, #[(⟨6, 695, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05365, maskMove31), (EN.Certificate.SharedKeys.v16464, maskMove64), (EN.Certificate.SharedKeys.v17003, maskMove33), (EN.Certificate.SharedKeys.v18428, maskMove65), (EN.Certificate.SharedKeys.v18596, maskMove35), (EN.Certificate.SharedKeys.v18507, maskMove66), (EN.Certificate.SharedKeys.v18910, maskMove37), (EN.Certificate.SharedKeys.v22572, maskMove67), (EN.Certificate.SharedKeys.v22640, maskMove39), (EN.Certificate.SharedKeys.v22131, maskMove68), (EN.Certificate.SharedKeys.v22307, maskMove41), (EN.Certificate.SharedKeys.v22784, maskMove69), (EN.Certificate.SharedKeys.v22869, maskMove43), (EN.Certificate.SharedKeys.v25898, maskMove70), (EN.Certificate.SharedKeys.v25944, maskMove45), (EN.Certificate.SharedKeys.v26876, maskMove71), (EN.Certificate.SharedKeys.v26954, maskMove47), (EN.Certificate.SharedKeys.v22260, maskMove72), (EN.Certificate.SharedKeys.v24264, maskMove49), (EN.Certificate.SharedKeys.v25826, maskMove73), (EN.Certificate.SharedKeys.v26491, maskMove51), (EN.Certificate.SharedKeys.v26149, maskMove74), (EN.Certificate.SharedKeys.v26711, maskMove53), (EN.Certificate.SharedKeys.v28950, maskMove75), (EN.Certificate.SharedKeys.v28996, maskMove55), (EN.Certificate.SharedKeys.v28344, maskMove76), (EN.Certificate.SharedKeys.v28410, maskMove57), (EN.Certificate.SharedKeys.v29033, maskMove77), (EN.Certificate.SharedKeys.v29076, maskMove59), (EN.Certificate.SharedKeys.v29262, maskMove78), (EN.Certificate.SharedKeys.v29340, maskMove61), (EN.Certificate.SharedKeys.v29562, maskMove79), (EN.Certificate.SharedKeys.v29653, maskMove63)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1702215) 67108864, #[(⟨6, 695, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2923, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05364, maskMove31), (EN.Certificate.SharedKeys.v16890, maskMove80), (EN.Certificate.SharedKeys.v17102, maskMove34), (EN.Certificate.SharedKeys.v18428, maskMove65), (EN.Certificate.SharedKeys.v18596, maskMove35), (EN.Certificate.SharedKeys.v21885, maskMove81), (EN.Certificate.SharedKeys.v22015, maskMove38), (EN.Certificate.SharedKeys.v22572, maskMove67), (EN.Certificate.SharedKeys.v22640, maskMove39), (EN.Certificate.SharedKeys.v19080, maskMove82), (EN.Certificate.SharedKeys.v19248, maskMove42), (EN.Certificate.SharedKeys.v22784, maskMove69), (EN.Certificate.SharedKeys.v22869, maskMove43), (EN.Certificate.SharedKeys.v26193, maskMove83), (EN.Certificate.SharedKeys.v26259, maskMove46), (EN.Certificate.SharedKeys.v26876, maskMove71), (EN.Certificate.SharedKeys.v26954, maskMove47), (EN.Certificate.SharedKeys.v24665, maskMove84), (EN.Certificate.SharedKeys.v24832, maskMove50), (EN.Certificate.SharedKeys.v25826, maskMove73), (EN.Certificate.SharedKeys.v26491, maskMove51), (EN.Certificate.SharedKeys.v28168, maskMove85), (EN.Certificate.SharedKeys.v28234, maskMove54), (EN.Certificate.SharedKeys.v28950, maskMove75), (EN.Certificate.SharedKeys.v28996, maskMove55), (EN.Certificate.SharedKeys.v27845, maskMove86), (EN.Certificate.SharedKeys.v27911, maskMove58), (EN.Certificate.SharedKeys.v29033, maskMove77), (EN.Certificate.SharedKeys.v29076, maskMove59), (EN.Certificate.SharedKeys.v29406, maskMove87), (EN.Certificate.SharedKeys.v29484, maskMove62), (EN.Certificate.SharedKeys.v29562, maskMove79), (EN.Certificate.SharedKeys.v29653, maskMove63)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-258017) 4194304, #[(⟨6, 695, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6823, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05363, maskMove31), (EN.Certificate.SharedKeys.v17955, maskMove88), (EN.Certificate.SharedKeys.v18188, maskMove36), (EN.Certificate.SharedKeys.v18507, maskMove66), (EN.Certificate.SharedKeys.v18910, maskMove37), (EN.Certificate.SharedKeys.v21885, maskMove81), (EN.Certificate.SharedKeys.v22015, maskMove38), (EN.Certificate.SharedKeys.v22572, maskMove67), (EN.Certificate.SharedKeys.v22640, maskMove39), (EN.Certificate.SharedKeys.v25683, maskMove89), (EN.Certificate.SharedKeys.v25716, maskMove44), (EN.Certificate.SharedKeys.v25898, maskMove70), (EN.Certificate.SharedKeys.v25944, maskMove45), (EN.Certificate.SharedKeys.v26193, maskMove83), (EN.Certificate.SharedKeys.v26259, maskMove46), (EN.Certificate.SharedKeys.v26876, maskMove71), (EN.Certificate.SharedKeys.v26954, maskMove47), (EN.Certificate.SharedKeys.v26015, maskMove90), (EN.Certificate.SharedKeys.v26590, maskMove52), (EN.Certificate.SharedKeys.v26149, maskMove74), (EN.Certificate.SharedKeys.v26711, maskMove53), (EN.Certificate.SharedKeys.v28168, maskMove85), (EN.Certificate.SharedKeys.v28234, maskMove54), (EN.Certificate.SharedKeys.v28950, maskMove75), (EN.Certificate.SharedKeys.v28996, maskMove55), (EN.Certificate.SharedKeys.v29130, maskMove91), (EN.Certificate.SharedKeys.v29196, maskMove60), (EN.Certificate.SharedKeys.v29262, maskMove78), (EN.Certificate.SharedKeys.v29340, maskMove61), (EN.Certificate.SharedKeys.v29406, maskMove87), (EN.Certificate.SharedKeys.v29484, maskMove62), (EN.Certificate.SharedKeys.v29562, maskMove79), (EN.Certificate.SharedKeys.v29653, maskMove63)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-23047565) 67108864, #[(⟨6, 695, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6830, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05362, maskMove31), (EN.Certificate.SharedKeys.v18144, maskMove92), (EN.Certificate.SharedKeys.v18330, maskMove40), (EN.Certificate.SharedKeys.v22131, maskMove68), (EN.Certificate.SharedKeys.v22307, maskMove41), (EN.Certificate.SharedKeys.v19080, maskMove82), (EN.Certificate.SharedKeys.v19248, maskMove42), (EN.Certificate.SharedKeys.v22784, maskMove69), (EN.Certificate.SharedKeys.v22869, maskMove43), (EN.Certificate.SharedKeys.v25683, maskMove89), (EN.Certificate.SharedKeys.v25716, maskMove44), (EN.Certificate.SharedKeys.v25898, maskMove70), (EN.Certificate.SharedKeys.v25944, maskMove45), (EN.Certificate.SharedKeys.v26193, maskMove83), (EN.Certificate.SharedKeys.v26259, maskMove46), (EN.Certificate.SharedKeys.v26876, maskMove71), (EN.Certificate.SharedKeys.v26954, maskMove47), (EN.Certificate.SharedKeys.v27538, maskMove93), (EN.Certificate.SharedKeys.v27593, maskMove56), (EN.Certificate.SharedKeys.v28344, maskMove76), (EN.Certificate.SharedKeys.v28410, maskMove57), (EN.Certificate.SharedKeys.v27845, maskMove86), (EN.Certificate.SharedKeys.v27911, maskMove58), (EN.Certificate.SharedKeys.v29033, maskMove77), (EN.Certificate.SharedKeys.v29076, maskMove59), (EN.Certificate.SharedKeys.v29130, maskMove91), (EN.Certificate.SharedKeys.v29196, maskMove60), (EN.Certificate.SharedKeys.v29262, maskMove78), (EN.Certificate.SharedKeys.v29340, maskMove61), (EN.Certificate.SharedKeys.v29406, maskMove87), (EN.Certificate.SharedKeys.v29484, maskMove62), (EN.Certificate.SharedKeys.v29562, maskMove79), (EN.Certificate.SharedKeys.v29653, maskMove63)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨695, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-1470635) 33554432, #[(⟨6, 695, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39526, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05361, maskMove31), (EN.Certificate.SharedKeys.v21847, maskMove94), (EN.Certificate.SharedKeys.v24204, maskMove48), (EN.Certificate.SharedKeys.v22260, maskMove72), (EN.Certificate.SharedKeys.v24264, maskMove49), (EN.Certificate.SharedKeys.v24665, maskMove84), (EN.Certificate.SharedKeys.v24832, maskMove50), (EN.Certificate.SharedKeys.v25826, maskMove73), (EN.Certificate.SharedKeys.v26491, maskMove51), (EN.Certificate.SharedKeys.v26015, maskMove90), (EN.Certificate.SharedKeys.v26590, maskMove52), (EN.Certificate.SharedKeys.v26149, maskMove74), (EN.Certificate.SharedKeys.v26711, maskMove53), (EN.Certificate.SharedKeys.v28168, maskMove85), (EN.Certificate.SharedKeys.v28234, maskMove54), (EN.Certificate.SharedKeys.v28950, maskMove75), (EN.Certificate.SharedKeys.v28996, maskMove55), (EN.Certificate.SharedKeys.v27538, maskMove93), (EN.Certificate.SharedKeys.v27593, maskMove56), (EN.Certificate.SharedKeys.v28344, maskMove76), (EN.Certificate.SharedKeys.v28410, maskMove57), (EN.Certificate.SharedKeys.v27845, maskMove86), (EN.Certificate.SharedKeys.v27911, maskMove58), (EN.Certificate.SharedKeys.v29033, maskMove77), (EN.Certificate.SharedKeys.v29076, maskMove59), (EN.Certificate.SharedKeys.v29130, maskMove91), (EN.Certificate.SharedKeys.v29196, maskMove60), (EN.Certificate.SharedKeys.v29262, maskMove78), (EN.Certificate.SharedKeys.v29340, maskMove61), (EN.Certificate.SharedKeys.v29406, maskMove87), (EN.Certificate.SharedKeys.v29484, maskMove62), (EN.Certificate.SharedKeys.v29562, maskMove79), (EN.Certificate.SharedKeys.v29653, maskMove63)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 2), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-480209) 67108864, #[(⟨4, 31, 1, 1, #[0, 1, 1, 0]⟩, 1), (⟨4, 31, 1, 1, #[0, 2, 1, 0]⟩, -1), (⟨5, 63, 4, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 4, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 255, 3, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00593, maskMove95), (EN.Certificate.SharedKeys.v01675, maskMove96), (EN.Certificate.SharedKeys.v01784, maskMove97), (EN.Certificate.SharedKeys.v03032, maskMove98), (EN.Certificate.SharedKeys.v03348, maskMove99), (EN.Certificate.SharedKeys.v03071, maskMove100), (EN.Certificate.SharedKeys.v03472, maskMove101), (EN.Certificate.SharedKeys.v03614, maskMove102), (EN.Certificate.SharedKeys.v03710, maskMove103)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 2), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-107853) 67108864, #[(⟨4, 31, 1, 1, #[0, 1, 1, 0]⟩, 1), (⟨4, 31, 1, 1, #[0, 1, 2, 0]⟩, -1), (⟨5, 187, 0, 0, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 4, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 5, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00590, maskMove95), (EN.Certificate.SharedKeys.v02046, maskMove104), (EN.Certificate.SharedKeys.v02798, maskMove105), (EN.Certificate.SharedKeys.v03032, maskMove98), (EN.Certificate.SharedKeys.v03348, maskMove99), (EN.Certificate.SharedKeys.v03106, maskMove106), (EN.Certificate.SharedKeys.v03528, maskMove107), (EN.Certificate.SharedKeys.v03614, maskMove102), (EN.Certificate.SharedKeys.v03710, maskMove103)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 2), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-505969) 33554432, #[(⟨4, 31, 1, 1, #[0, 1, 1, 0]⟩, 1), (⟨4, 31, 1, 1, #[1, 1, 1, 0]⟩, -1), (⟨5, 63, 1, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 255, 3, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 495, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00603, maskMove95), (EN.Certificate.SharedKeys.v01533, maskMove0), (EN.Certificate.SharedKeys.v01784, maskMove97), (EN.Certificate.SharedKeys.v02798, maskMove105), (EN.Certificate.SharedKeys.v03348, maskMove99), (EN.Certificate.SharedKeys.v02932, maskMove108), (EN.Certificate.SharedKeys.v03472, maskMove101), (EN.Certificate.SharedKeys.v03528, maskMove107), (EN.Certificate.SharedKeys.v03710, maskMove103)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 2), #[0, 1, 1, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-838661) 67108864, #[(⟨4, 31, 1, 1, #[0, 1, 1, 0]⟩, 1), (⟨4, 31, 1, 1, #[0, 1, 1, 1]⟩, -1), (⟨5, 187, 5, 5, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 223, 6, 6, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 1, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 495, 5, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 255, 3, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 495, 0, 0, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 1, 1, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00589, maskMove95), (EN.Certificate.SharedKeys.v02247, maskMove109), (EN.Certificate.SharedKeys.v02932, maskMove108), (EN.Certificate.SharedKeys.v03071, maskMove100), (EN.Certificate.SharedKeys.v03472, maskMove101), (EN.Certificate.SharedKeys.v03106, maskMove106), (EN.Certificate.SharedKeys.v03528, maskMove107), (EN.Certificate.SharedKeys.v03614, maskMove102), (EN.Certificate.SharedKeys.v03710, maskMove103)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (18567) 8388608, #[(⟨5, 187, 0, 0, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 187, 0, 0, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 695, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02037, maskMove110), (EN.Certificate.SharedKeys.v05373, maskMove111), (EN.Certificate.SharedKeys.v06464, maskMove112), (EN.Certificate.SharedKeys.v07501, maskMove113), (EN.Certificate.SharedKeys.v08912, maskMove114), (EN.Certificate.SharedKeys.v08717, maskMove115), (EN.Certificate.SharedKeys.v09222, maskMove116), (EN.Certificate.SharedKeys.v12022, maskMove117), (EN.Certificate.SharedKeys.v12140, maskMove118), (EN.Certificate.SharedKeys.v09987, maskMove119), (EN.Certificate.SharedKeys.v12675, maskMove120), (EN.Certificate.SharedKeys.v11000, maskMove121), (EN.Certificate.SharedKeys.v13418, maskMove122), (EN.Certificate.SharedKeys.v13523, maskMove123), (EN.Certificate.SharedKeys.v13726, maskMove124), (EN.Certificate.SharedKeys.v13968, maskMove125), (EN.Certificate.SharedKeys.v14244, maskMove126)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (48021) 16777216, #[(⟨5, 187, 0, 0, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 187, 0, 0, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 635, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5911, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02046, maskMove110), (EN.Certificate.SharedKeys.v04563, maskMove127), (EN.Certificate.SharedKeys.v06407, maskMove128), (EN.Certificate.SharedKeys.v06464, maskMove112), (EN.Certificate.SharedKeys.v08912, maskMove114), (EN.Certificate.SharedKeys.v06658, maskMove129), (EN.Certificate.SharedKeys.v09180, maskMove130), (EN.Certificate.SharedKeys.v09222, maskMove116), (EN.Certificate.SharedKeys.v12140, maskMove118), (EN.Certificate.SharedKeys.v12375, maskMove131), (EN.Certificate.SharedKeys.v12648, maskMove132), (EN.Certificate.SharedKeys.v12675, maskMove120), (EN.Certificate.SharedKeys.v13418, maskMove122), (EN.Certificate.SharedKeys.v12876, maskMove133), (EN.Certificate.SharedKeys.v13663, maskMove134), (EN.Certificate.SharedKeys.v13726, maskMove124), (EN.Certificate.SharedKeys.v14244, maskMove126)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05568
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05584

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 3
  source := 187
  destination := 187
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 4
  source := 875
  destination := 695
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 891
  destination := 763
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 4
  source := 2923
  destination := 955
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 4
  source := 2939
  destination := 1783
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 4
  source := 9067
  destination := 1781
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 9083
  destination := 1789
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 4
  source := 11115
  destination := 5875
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 4
  source := 11131
  destination := 5879
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 4
  source := 17259
  destination := 1885
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 17275
  destination := 5943
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 19307
  destination := 2013
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 19323
  destination := 6007
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 4
  source := 25451
  destination := 6010
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 25467
  destination := 6011
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 4
  source := 27499
  destination := 6014
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 27515
  destination := 6015
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 4
  source := 8811
  destination := 758
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 8827
  destination := 766
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 10859
  destination := 1781
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 10875
  destination := 1789
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 25195
  destination := 5948
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 25211
  destination := 5949
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 27243
  destination := 6010
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 27259
  destination := 6011
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 17003
  destination := 1780
  witness := ⟨#[3, 1, 2, 4, 0, 5], #[4, 1, 2, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 17019
  destination := 5911
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 19051
  destination := 1885
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 19067
  destination := 5943
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 3
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 4
  source := 383
  destination := 255
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 4
  source := 2175
  destination := 703
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 4
  source := 2431
  destination := 767
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 4
  source := 8319
  destination := 703
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 4
  source := 8575
  destination := 767
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 4
  source := 10367
  destination := 1759
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 4
  source := 10623
  destination := 1791
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 4
  source := 16511
  destination := 927
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 4
  source := 16767
  destination := 959
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 4
  source := 18559
  destination := 1887
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 4
  source := 18815
  destination := 1919
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 4
  source := 24703
  destination := 1887
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 4
  source := 24959
  destination := 1919
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 4
  source := 26751
  destination := 2015
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 4
  source := 27007
  destination := 2047
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 4
  source := 2159
  destination := 695
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 4
  source := 2415
  destination := 763
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 4
  source := 10351
  destination := 1751
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 4
  source := 10607
  destination := 1789
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 4
  source := 18543
  destination := 1885
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 4
  source := 18799
  destination := 1917
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 4
  source := 26735
  destination := 2014
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 4
  source := 26991
  destination := 2046
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 4
  source := 367
  destination := 247
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 8559
  destination := 763
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 4
  source := 16751
  destination := 957
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 4
  source := 24943
  destination := 1917
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 8303
  destination := 695
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 24687
  destination := 1885
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 16495
  destination := 923
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 695
  destination := 695
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 2423
  destination := 2423
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 3447
  destination := 2927
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 18807
  destination := 2939
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 19831
  destination := 6895
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 133495
  destination := 6831
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 134519
  destination := 7087
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 149879
  destination := 39535
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 150903
  destination := 39663
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 526711
  destination := 6845
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 527735
  destination := 39543
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 543095
  destination := 7101
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 544119
  destination := 39671
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 657783
  destination := 43823
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 658807
  destination := 43887
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 674167
  destination := 43895
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 675191
  destination := 44015
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1050999
  destination := 41955
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1052023
  destination := 41959
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1067383
  destination := 42223
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 1068407
  destination := 44007
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 1182071
  destination := 44009
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 1183095
  destination := 44011
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 1198455
  destination := 44463
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1199479
  destination := 44527
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 1575287
  destination := 44343
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1576311
  destination := 44471
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1591671
  destination := 44407
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 1592695
  destination := 44535
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 1706359
  destination := 44537
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 1707383
  destination := 44539
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 1722743
  destination := 44541
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 1723767
  destination := 44543
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 3415
  destination := 2547
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 19799
  destination := 6891
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 134487
  destination := 6893
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 150871
  destination := 39659
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 527703
  destination := 39539
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 544087
  destination := 39667
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 658775
  destination := 43885
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 5
  source := 675159
  destination := 44014
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 5
  source := 1051991
  destination := 39542
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 5
  source := 1068375
  destination := 43879
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 5
  source := 1183063
  destination := 43893
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 5
  source := 1199447
  destination := 44526
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 5
  source := 1576279
  destination := 44470
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 5
  source := 1592663
  destination := 44534
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 5
  source := 1707351
  destination := 44538
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 5
  source := 1723735
  destination := 44542
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 5
  source := 18775
  destination := 2923
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 5
  source := 149847
  destination := 39527
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 5
  source := 543063
  destination := 7093
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 5
  source := 674135
  destination := 43894
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 5
  source := 1067351
  destination := 42219
  witness := ⟨#[1, 2, 0, 6, 5, 3, 4], #[2, 0, 1, 5, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove115 : CheckedMaskMove where
  level := 5
  source := 1198423
  destination := 44462
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove116 : CheckedMaskMove where
  level := 5
  source := 1591639
  destination := 44406
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove117 : CheckedMaskMove where
  level := 5
  source := 1722711
  destination := 44540
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove118 : CheckedMaskMove where
  level := 5
  source := 133463
  destination := 6823
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove119 : CheckedMaskMove where
  level := 5
  source := 657751
  destination := 43821
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove120 : CheckedMaskMove where
  level := 5
  source := 1182039
  destination := 43889
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove121 : CheckedMaskMove where
  level := 5
  source := 1706327
  destination := 44536
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove122 : CheckedMaskMove where
  level := 5
  source := 526679
  destination := 6830
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove123 : CheckedMaskMove where
  level := 5
  source := 1575255
  destination := 44342
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove124 : CheckedMaskMove where
  level := 5
  source := 1050967
  destination := 39526
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove125 : CheckedMaskMove where
  level := 4
  source := 2667
  destination := 695
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove126 : CheckedMaskMove where
  level := 4
  source := 2683
  destination := 763
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove127 : CheckedMaskMove where
  level := 4
  source := 635
  destination := 635
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (318851) 67108864, #[(⟨5, 187, 0, 0, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 187, 0, 0, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 695, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02041, maskMove0), (EN.Certificate.SharedKeys.v05217, maskMove1), (EN.Certificate.SharedKeys.v06407, maskMove2), (EN.Certificate.SharedKeys.v07501, maskMove3), (EN.Certificate.SharedKeys.v08912, maskMove4), (EN.Certificate.SharedKeys.v08659, maskMove5), (EN.Certificate.SharedKeys.v09180, maskMove6), (EN.Certificate.SharedKeys.v12022, maskMove7), (EN.Certificate.SharedKeys.v12140, maskMove8), (EN.Certificate.SharedKeys.v09860, maskMove9), (EN.Certificate.SharedKeys.v12648, maskMove10), (EN.Certificate.SharedKeys.v11000, maskMove11), (EN.Certificate.SharedKeys.v13418, maskMove12), (EN.Certificate.SharedKeys.v13460, maskMove13), (EN.Certificate.SharedKeys.v13663, maskMove14), (EN.Certificate.SharedKeys.v13968, maskMove15), (EN.Certificate.SharedKeys.v14244, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-347215) 33554432, #[(⟨5, 187, 0, 0, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 187, 0, 0, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 758, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5948, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02036, maskMove0), (EN.Certificate.SharedKeys.v05824, maskMove17), (EN.Certificate.SharedKeys.v06658, maskMove18), (EN.Certificate.SharedKeys.v08659, maskMove5), (EN.Certificate.SharedKeys.v09180, maskMove6), (EN.Certificate.SharedKeys.v08717, maskMove19), (EN.Certificate.SharedKeys.v09222, maskMove20), (EN.Certificate.SharedKeys.v12022, maskMove7), (EN.Certificate.SharedKeys.v12140, maskMove8), (EN.Certificate.SharedKeys.v12748, maskMove21), (EN.Certificate.SharedKeys.v12876, maskMove22), (EN.Certificate.SharedKeys.v13460, maskMove13), (EN.Certificate.SharedKeys.v13663, maskMove14), (EN.Certificate.SharedKeys.v13523, maskMove23), (EN.Certificate.SharedKeys.v13726, maskMove24), (EN.Certificate.SharedKeys.v13968, maskMove15), (EN.Certificate.SharedKeys.v14244, maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-72847) 8388608, #[(⟨5, 187, 0, 0, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 187, 0, 0, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1780, 6, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5948, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02035, maskMove0), (EN.Certificate.SharedKeys.v08620, maskMove25), (EN.Certificate.SharedKeys.v12375, maskMove26), (EN.Certificate.SharedKeys.v09860, maskMove9), (EN.Certificate.SharedKeys.v12648, maskMove10), (EN.Certificate.SharedKeys.v09987, maskMove27), (EN.Certificate.SharedKeys.v12675, maskMove28), (EN.Certificate.SharedKeys.v11000, maskMove11), (EN.Certificate.SharedKeys.v13418, maskMove12), (EN.Certificate.SharedKeys.v12748, maskMove21), (EN.Certificate.SharedKeys.v12876, maskMove22), (EN.Certificate.SharedKeys.v13460, maskMove13), (EN.Certificate.SharedKeys.v13663, maskMove14), (EN.Certificate.SharedKeys.v13523, maskMove23), (EN.Certificate.SharedKeys.v13726, maskMove24), (EN.Certificate.SharedKeys.v13968, maskMove15), (EN.Certificate.SharedKeys.v14244, maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨63, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-20501) 4194304, #[(⟨5, 63, 4, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 63, 4, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 127, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 703, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 255, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 703, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1759, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1791, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 927, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01675, maskMove29), (EN.Certificate.SharedKeys.v04201, maskMove30), (EN.Certificate.SharedKeys.v04439, maskMove31), (EN.Certificate.SharedKeys.v05800, maskMove32), (EN.Certificate.SharedKeys.v06970, maskMove33), (EN.Certificate.SharedKeys.v05811, maskMove34), (EN.Certificate.SharedKeys.v06995, maskMove35), (EN.Certificate.SharedKeys.v08526, maskMove36), (EN.Certificate.SharedKeys.v09471, maskMove37), (EN.Certificate.SharedKeys.v07387, maskMove38), (EN.Certificate.SharedKeys.v08043, maskMove39), (EN.Certificate.SharedKeys.v10181, maskMove40), (EN.Certificate.SharedKeys.v10894, maskMove41), (EN.Certificate.SharedKeys.v10205, maskMove42), (EN.Certificate.SharedKeys.v10918, maskMove43), (EN.Certificate.SharedKeys.v11471, maskMove44), (EN.Certificate.SharedKeys.v11753, maskMove45)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨63, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (462959) 33554432, #[(⟨5, 63, 4, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 63, 4, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 695, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1751, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2046, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01666, maskMove29), (EN.Certificate.SharedKeys.v05372, maskMove46), (EN.Certificate.SharedKeys.v05800, maskMove32), (EN.Certificate.SharedKeys.v06589, maskMove47), (EN.Certificate.SharedKeys.v06970, maskMove33), (EN.Certificate.SharedKeys.v08443, maskMove48), (EN.Certificate.SharedKeys.v08526, maskMove36), (EN.Certificate.SharedKeys.v09321, maskMove49), (EN.Certificate.SharedKeys.v09471, maskMove37), (EN.Certificate.SharedKeys.v09984, maskMove50), (EN.Certificate.SharedKeys.v10181, maskMove40), (EN.Certificate.SharedKeys.v10659, maskMove51), (EN.Certificate.SharedKeys.v10894, maskMove41), (EN.Certificate.SharedKeys.v11246, maskMove52), (EN.Certificate.SharedKeys.v11471, maskMove44), (EN.Certificate.SharedKeys.v11598, maskMove53), (EN.Certificate.SharedKeys.v11753, maskMove45)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨63, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-70063) 67108864, #[(⟨5, 63, 4, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 63, 4, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 247, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 255, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01670, maskMove29), (EN.Certificate.SharedKeys.v04276, maskMove54), (EN.Certificate.SharedKeys.v04439, maskMove31), (EN.Certificate.SharedKeys.v06589, maskMove47), (EN.Certificate.SharedKeys.v06970, maskMove33), (EN.Certificate.SharedKeys.v06636, maskMove55), (EN.Certificate.SharedKeys.v06995, maskMove35), (EN.Certificate.SharedKeys.v09321, maskMove49), (EN.Certificate.SharedKeys.v09471, maskMove37), (EN.Certificate.SharedKeys.v07680, maskMove56), (EN.Certificate.SharedKeys.v08043, maskMove39), (EN.Certificate.SharedKeys.v10659, maskMove51), (EN.Certificate.SharedKeys.v10894, maskMove41), (EN.Certificate.SharedKeys.v10685, maskMove57), (EN.Certificate.SharedKeys.v10918, maskMove43), (EN.Certificate.SharedKeys.v11598, maskMove53), (EN.Certificate.SharedKeys.v11753, maskMove45)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨63, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-308635) 33554432, #[(⟨5, 63, 4, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 63, 4, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 695, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1759, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1791, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01665, maskMove29), (EN.Certificate.SharedKeys.v05405, maskMove58), (EN.Certificate.SharedKeys.v05811, maskMove34), (EN.Certificate.SharedKeys.v06636, maskMove55), (EN.Certificate.SharedKeys.v06995, maskMove35), (EN.Certificate.SharedKeys.v08443, maskMove48), (EN.Certificate.SharedKeys.v08526, maskMove36), (EN.Certificate.SharedKeys.v09321, maskMove49), (EN.Certificate.SharedKeys.v09471, maskMove37), (EN.Certificate.SharedKeys.v10010, maskMove59), (EN.Certificate.SharedKeys.v10205, maskMove42), (EN.Certificate.SharedKeys.v10685, maskMove57), (EN.Certificate.SharedKeys.v10918, maskMove43), (EN.Certificate.SharedKeys.v11246, maskMove52), (EN.Certificate.SharedKeys.v11471, maskMove44), (EN.Certificate.SharedKeys.v11598, maskMove53), (EN.Certificate.SharedKeys.v11753, maskMove45)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨63, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (19665) 8388608, #[(⟨5, 63, 4, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 63, 4, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 923, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 927, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2047, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01664, maskMove29), (EN.Certificate.SharedKeys.v07191, maskMove60), (EN.Certificate.SharedKeys.v07387, maskMove38), (EN.Certificate.SharedKeys.v07680, maskMove56), (EN.Certificate.SharedKeys.v08043, maskMove39), (EN.Certificate.SharedKeys.v09984, maskMove50), (EN.Certificate.SharedKeys.v10181, maskMove40), (EN.Certificate.SharedKeys.v10659, maskMove51), (EN.Certificate.SharedKeys.v10894, maskMove41), (EN.Certificate.SharedKeys.v10010, maskMove59), (EN.Certificate.SharedKeys.v10205, maskMove42), (EN.Certificate.SharedKeys.v10685, maskMove57), (EN.Certificate.SharedKeys.v10918, maskMove43), (EN.Certificate.SharedKeys.v11246, maskMove52), (EN.Certificate.SharedKeys.v11471, maskMove44), (EN.Certificate.SharedKeys.v11598, maskMove53), (EN.Certificate.SharedKeys.v11753, maskMove45)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨695, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-412361) 67108864, #[(⟨6, 695, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05373, maskMove61), (EN.Certificate.SharedKeys.v16327, maskMove62), (EN.Certificate.SharedKeys.v17004, maskMove63), (EN.Certificate.SharedKeys.v17104, maskMove64), (EN.Certificate.SharedKeys.v18597, maskMove65), (EN.Certificate.SharedKeys.v18190, maskMove66), (EN.Certificate.SharedKeys.v18911, maskMove67), (EN.Certificate.SharedKeys.v22017, maskMove68), (EN.Certificate.SharedKeys.v22641, maskMove69), (EN.Certificate.SharedKeys.v18333, maskMove70), (EN.Certificate.SharedKeys.v22311, maskMove71), (EN.Certificate.SharedKeys.v19250, maskMove72), (EN.Certificate.SharedKeys.v22872, maskMove73), (EN.Certificate.SharedKeys.v25717, maskMove74), (EN.Certificate.SharedKeys.v25949, maskMove75), (EN.Certificate.SharedKeys.v26276, maskMove76), (EN.Certificate.SharedKeys.v26977, maskMove77), (EN.Certificate.SharedKeys.v24183, maskMove78), (EN.Certificate.SharedKeys.v24243, maskMove79), (EN.Certificate.SharedKeys.v24841, maskMove80), (EN.Certificate.SharedKeys.v26466, maskMove81), (EN.Certificate.SharedKeys.v26552, maskMove82), (EN.Certificate.SharedKeys.v26673, maskMove83), (EN.Certificate.SharedKeys.v28250, maskMove84), (EN.Certificate.SharedKeys.v28997, maskMove85), (EN.Certificate.SharedKeys.v27604, maskMove86), (EN.Certificate.SharedKeys.v28427, maskMove87), (EN.Certificate.SharedKeys.v27928, maskMove88), (EN.Certificate.SharedKeys.v29078, maskMove89), (EN.Certificate.SharedKeys.v29197, maskMove90), (EN.Certificate.SharedKeys.v29341, maskMove91), (EN.Certificate.SharedKeys.v29485, maskMove92), (EN.Certificate.SharedKeys.v29654, maskMove93)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨695, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (107721) 16777216, #[(⟨6, 695, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05372, maskMove61), (EN.Certificate.SharedKeys.v16444, maskMove94), (EN.Certificate.SharedKeys.v17004, maskMove63), (EN.Certificate.SharedKeys.v18411, maskMove95), (EN.Certificate.SharedKeys.v18597, maskMove65), (EN.Certificate.SharedKeys.v18476, maskMove96), (EN.Certificate.SharedKeys.v18911, maskMove67), (EN.Certificate.SharedKeys.v22553, maskMove97), (EN.Certificate.SharedKeys.v22641, maskMove69), (EN.Certificate.SharedKeys.v22134, maskMove98), (EN.Certificate.SharedKeys.v22311, maskMove71), (EN.Certificate.SharedKeys.v22788, maskMove99), (EN.Certificate.SharedKeys.v22872, maskMove73), (EN.Certificate.SharedKeys.v25905, maskMove100), (EN.Certificate.SharedKeys.v25949, maskMove75), (EN.Certificate.SharedKeys.v26899, maskMove101), (EN.Certificate.SharedKeys.v26977, maskMove77), (EN.Certificate.SharedKeys.v22235, maskMove102), (EN.Certificate.SharedKeys.v24243, maskMove79), (EN.Certificate.SharedKeys.v25793, maskMove103), (EN.Certificate.SharedKeys.v26466, maskMove81), (EN.Certificate.SharedKeys.v26125, maskMove104), (EN.Certificate.SharedKeys.v26673, maskMove83), (EN.Certificate.SharedKeys.v28951, maskMove105), (EN.Certificate.SharedKeys.v28997, maskMove85), (EN.Certificate.SharedKeys.v28361, maskMove106), (EN.Certificate.SharedKeys.v28427, maskMove87), (EN.Certificate.SharedKeys.v29035, maskMove107), (EN.Certificate.SharedKeys.v29078, maskMove89), (EN.Certificate.SharedKeys.v29263, maskMove108), (EN.Certificate.SharedKeys.v29341, maskMove91), (EN.Certificate.SharedKeys.v29563, maskMove109), (EN.Certificate.SharedKeys.v29654, maskMove93)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨695, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-553487) 67108864, #[(⟨6, 695, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2923, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05371, maskMove61), (EN.Certificate.SharedKeys.v16880, maskMove110), (EN.Certificate.SharedKeys.v17104, maskMove64), (EN.Certificate.SharedKeys.v18411, maskMove95), (EN.Certificate.SharedKeys.v18597, maskMove65), (EN.Certificate.SharedKeys.v21888, maskMove111), (EN.Certificate.SharedKeys.v22017, maskMove68), (EN.Certificate.SharedKeys.v22553, maskMove97), (EN.Certificate.SharedKeys.v22641, maskMove69), (EN.Certificate.SharedKeys.v19083, maskMove112), (EN.Certificate.SharedKeys.v19250, maskMove72), (EN.Certificate.SharedKeys.v22788, maskMove99), (EN.Certificate.SharedKeys.v22872, maskMove73), (EN.Certificate.SharedKeys.v26210, maskMove113), (EN.Certificate.SharedKeys.v26276, maskMove76), (EN.Certificate.SharedKeys.v26899, maskMove101), (EN.Certificate.SharedKeys.v26977, maskMove77), (EN.Certificate.SharedKeys.v24654, maskMove114), (EN.Certificate.SharedKeys.v24841, maskMove80), (EN.Certificate.SharedKeys.v25793, maskMove103), (EN.Certificate.SharedKeys.v26466, maskMove81), (EN.Certificate.SharedKeys.v28184, maskMove115), (EN.Certificate.SharedKeys.v28250, maskMove84), (EN.Certificate.SharedKeys.v28951, maskMove105), (EN.Certificate.SharedKeys.v28997, maskMove85), (EN.Certificate.SharedKeys.v27862, maskMove116), (EN.Certificate.SharedKeys.v27928, maskMove88), (EN.Certificate.SharedKeys.v29035, maskMove107), (EN.Certificate.SharedKeys.v29078, maskMove89), (EN.Certificate.SharedKeys.v29407, maskMove117), (EN.Certificate.SharedKeys.v29485, maskMove92), (EN.Certificate.SharedKeys.v29563, maskMove109), (EN.Certificate.SharedKeys.v29654, maskMove93)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨695, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-24061) 33554432, #[(⟨6, 695, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6823, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05370, maskMove61), (EN.Certificate.SharedKeys.v17957, maskMove118), (EN.Certificate.SharedKeys.v18190, maskMove66), (EN.Certificate.SharedKeys.v18476, maskMove96), (EN.Certificate.SharedKeys.v18911, maskMove67), (EN.Certificate.SharedKeys.v21888, maskMove111), (EN.Certificate.SharedKeys.v22017, maskMove68), (EN.Certificate.SharedKeys.v22553, maskMove97), (EN.Certificate.SharedKeys.v22641, maskMove69), (EN.Certificate.SharedKeys.v25686, maskMove119), (EN.Certificate.SharedKeys.v25717, maskMove74), (EN.Certificate.SharedKeys.v25905, maskMove100), (EN.Certificate.SharedKeys.v25949, maskMove75), (EN.Certificate.SharedKeys.v26210, maskMove113), (EN.Certificate.SharedKeys.v26276, maskMove76), (EN.Certificate.SharedKeys.v26899, maskMove101), (EN.Certificate.SharedKeys.v26977, maskMove77), (EN.Certificate.SharedKeys.v25991, maskMove120), (EN.Certificate.SharedKeys.v26552, maskMove82), (EN.Certificate.SharedKeys.v26125, maskMove104), (EN.Certificate.SharedKeys.v26673, maskMove83), (EN.Certificate.SharedKeys.v28184, maskMove115), (EN.Certificate.SharedKeys.v28250, maskMove84), (EN.Certificate.SharedKeys.v28951, maskMove105), (EN.Certificate.SharedKeys.v28997, maskMove85), (EN.Certificate.SharedKeys.v29131, maskMove121), (EN.Certificate.SharedKeys.v29197, maskMove90), (EN.Certificate.SharedKeys.v29263, maskMove108), (EN.Certificate.SharedKeys.v29341, maskMove91), (EN.Certificate.SharedKeys.v29407, maskMove117), (EN.Certificate.SharedKeys.v29485, maskMove92), (EN.Certificate.SharedKeys.v29563, maskMove109), (EN.Certificate.SharedKeys.v29654, maskMove93)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨695, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (14191) 4194304, #[(⟨6, 695, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6830, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05369, maskMove61), (EN.Certificate.SharedKeys.v18152, maskMove122), (EN.Certificate.SharedKeys.v18333, maskMove70), (EN.Certificate.SharedKeys.v22134, maskMove98), (EN.Certificate.SharedKeys.v22311, maskMove71), (EN.Certificate.SharedKeys.v19083, maskMove112), (EN.Certificate.SharedKeys.v19250, maskMove72), (EN.Certificate.SharedKeys.v22788, maskMove99), (EN.Certificate.SharedKeys.v22872, maskMove73), (EN.Certificate.SharedKeys.v25686, maskMove119), (EN.Certificate.SharedKeys.v25717, maskMove74), (EN.Certificate.SharedKeys.v25905, maskMove100), (EN.Certificate.SharedKeys.v25949, maskMove75), (EN.Certificate.SharedKeys.v26210, maskMove113), (EN.Certificate.SharedKeys.v26276, maskMove76), (EN.Certificate.SharedKeys.v26899, maskMove101), (EN.Certificate.SharedKeys.v26977, maskMove77), (EN.Certificate.SharedKeys.v27549, maskMove123), (EN.Certificate.SharedKeys.v27604, maskMove86), (EN.Certificate.SharedKeys.v28361, maskMove106), (EN.Certificate.SharedKeys.v28427, maskMove87), (EN.Certificate.SharedKeys.v27862, maskMove116), (EN.Certificate.SharedKeys.v27928, maskMove88), (EN.Certificate.SharedKeys.v29035, maskMove107), (EN.Certificate.SharedKeys.v29078, maskMove89), (EN.Certificate.SharedKeys.v29131, maskMove121), (EN.Certificate.SharedKeys.v29197, maskMove90), (EN.Certificate.SharedKeys.v29263, maskMove108), (EN.Certificate.SharedKeys.v29341, maskMove91), (EN.Certificate.SharedKeys.v29407, maskMove117), (EN.Certificate.SharedKeys.v29485, maskMove92), (EN.Certificate.SharedKeys.v29563, maskMove109), (EN.Certificate.SharedKeys.v29654, maskMove93)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨695, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-276691) 67108864, #[(⟨6, 695, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39526, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05368, maskMove61), (EN.Certificate.SharedKeys.v21830, maskMove124), (EN.Certificate.SharedKeys.v24183, maskMove78), (EN.Certificate.SharedKeys.v22235, maskMove102), (EN.Certificate.SharedKeys.v24243, maskMove79), (EN.Certificate.SharedKeys.v24654, maskMove114), (EN.Certificate.SharedKeys.v24841, maskMove80), (EN.Certificate.SharedKeys.v25793, maskMove103), (EN.Certificate.SharedKeys.v26466, maskMove81), (EN.Certificate.SharedKeys.v25991, maskMove120), (EN.Certificate.SharedKeys.v26552, maskMove82), (EN.Certificate.SharedKeys.v26125, maskMove104), (EN.Certificate.SharedKeys.v26673, maskMove83), (EN.Certificate.SharedKeys.v28184, maskMove115), (EN.Certificate.SharedKeys.v28250, maskMove84), (EN.Certificate.SharedKeys.v28951, maskMove105), (EN.Certificate.SharedKeys.v28997, maskMove85), (EN.Certificate.SharedKeys.v27549, maskMove123), (EN.Certificate.SharedKeys.v27604, maskMove86), (EN.Certificate.SharedKeys.v28361, maskMove106), (EN.Certificate.SharedKeys.v28427, maskMove87), (EN.Certificate.SharedKeys.v27862, maskMove116), (EN.Certificate.SharedKeys.v27928, maskMove88), (EN.Certificate.SharedKeys.v29035, maskMove107), (EN.Certificate.SharedKeys.v29078, maskMove89), (EN.Certificate.SharedKeys.v29131, maskMove121), (EN.Certificate.SharedKeys.v29197, maskMove90), (EN.Certificate.SharedKeys.v29263, maskMove108), (EN.Certificate.SharedKeys.v29341, maskMove91), (EN.Certificate.SharedKeys.v29407, maskMove117), (EN.Certificate.SharedKeys.v29485, maskMove92), (EN.Certificate.SharedKeys.v29563, maskMove109), (EN.Certificate.SharedKeys.v29654, maskMove93)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (0, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-337261) 67108864, #[(⟨5, 187, 0, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 187, 0, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 695, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 5, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02074, maskMove0), (EN.Certificate.SharedKeys.v05380, maskMove125), (EN.Certificate.SharedKeys.v06478, maskMove126), (EN.Certificate.SharedKeys.v07526, maskMove3), (EN.Certificate.SharedKeys.v08932, maskMove4), (EN.Certificate.SharedKeys.v08724, maskMove19), (EN.Certificate.SharedKeys.v09235, maskMove20), (EN.Certificate.SharedKeys.v12033, maskMove7), (EN.Certificate.SharedKeys.v12152, maskMove8), (EN.Certificate.SharedKeys.v10001, maskMove27), (EN.Certificate.SharedKeys.v12682, maskMove28), (EN.Certificate.SharedKeys.v11038, maskMove11), (EN.Certificate.SharedKeys.v13429, maskMove12), (EN.Certificate.SharedKeys.v13530, maskMove23), (EN.Certificate.SharedKeys.v13733, maskMove24), (EN.Certificate.SharedKeys.v13981, maskMove15), (EN.Certificate.SharedKeys.v14257, maskMove16)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (0, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (64235) 16777216, #[(⟨5, 187, 0, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 187, 0, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 635, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5911, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02083, maskMove0), (EN.Certificate.SharedKeys.v04575, maskMove127), (EN.Certificate.SharedKeys.v06428, maskMove2), (EN.Certificate.SharedKeys.v06478, maskMove126), (EN.Certificate.SharedKeys.v08932, maskMove4), (EN.Certificate.SharedKeys.v06678, maskMove18), (EN.Certificate.SharedKeys.v09193, maskMove6), (EN.Certificate.SharedKeys.v09235, maskMove20), (EN.Certificate.SharedKeys.v12152, maskMove8), (EN.Certificate.SharedKeys.v12344, maskMove26), (EN.Certificate.SharedKeys.v12660, maskMove10), (EN.Certificate.SharedKeys.v12682, maskMove28), (EN.Certificate.SharedKeys.v13429, maskMove12), (EN.Certificate.SharedKeys.v12889, maskMove22), (EN.Certificate.SharedKeys.v13677, maskMove14), (EN.Certificate.SharedKeys.v13733, maskMove24), (EN.Certificate.SharedKeys.v14257, maskMove16)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05584
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05600

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 3
  source := 187
  destination := 187
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 4
  source := 875
  destination := 695
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 891
  destination := 763
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 4
  source := 2923
  destination := 955
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 4
  source := 2939
  destination := 1783
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 4
  source := 9067
  destination := 1781
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 9083
  destination := 1789
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 4
  source := 11115
  destination := 5875
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 4
  source := 11131
  destination := 5879
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 4
  source := 17259
  destination := 1885
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 17275
  destination := 5943
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 19307
  destination := 2013
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 19323
  destination := 6007
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 4
  source := 25451
  destination := 6010
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 25467
  destination := 6011
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 4
  source := 27499
  destination := 6014
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 27515
  destination := 6015
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 4
  source := 8811
  destination := 758
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 8827
  destination := 766
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 10859
  destination := 1781
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 10875
  destination := 1789
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 25195
  destination := 5948
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 25211
  destination := 5949
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 27243
  destination := 6010
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 27259
  destination := 6011
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 17003
  destination := 1780
  witness := ⟨#[3, 1, 2, 4, 0, 5], #[4, 1, 2, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 17019
  destination := 5911
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 19051
  destination := 1885
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 19067
  destination := 5943
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 695
  destination := 695
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 2423
  destination := 2423
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 3447
  destination := 2927
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 18807
  destination := 2939
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 19831
  destination := 6895
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 133495
  destination := 6831
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 134519
  destination := 7087
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 149879
  destination := 39535
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 150903
  destination := 39663
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 526711
  destination := 6845
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 527735
  destination := 39543
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 543095
  destination := 7101
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 544119
  destination := 39671
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 657783
  destination := 43823
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 658807
  destination := 43887
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 674167
  destination := 43895
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 675191
  destination := 44015
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1050999
  destination := 41955
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1052023
  destination := 41959
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1067383
  destination := 42223
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1068407
  destination := 44007
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1182071
  destination := 44009
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1183095
  destination := 44011
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1198455
  destination := 44463
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1199479
  destination := 44527
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1575287
  destination := 44343
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1576311
  destination := 44471
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1591671
  destination := 44407
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1592695
  destination := 44535
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1706359
  destination := 44537
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1707383
  destination := 44539
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1722743
  destination := 44541
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1723767
  destination := 44543
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 3415
  destination := 2547
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 19799
  destination := 6891
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 134487
  destination := 6893
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 150871
  destination := 39659
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 527703
  destination := 39539
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 544087
  destination := 39667
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 658775
  destination := 43885
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 675159
  destination := 44014
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1051991
  destination := 39542
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1068375
  destination := 43879
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1183063
  destination := 43893
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1199447
  destination := 44526
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1576279
  destination := 44470
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1592663
  destination := 44534
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1707351
  destination := 44538
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1723735
  destination := 44542
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 18775
  destination := 2923
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 149847
  destination := 39527
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 543063
  destination := 7093
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 674135
  destination := 43894
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 1067351
  destination := 42219
  witness := ⟨#[1, 2, 0, 6, 5, 3, 4], #[2, 0, 1, 5, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 1198423
  destination := 44462
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 1591639
  destination := 44406
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1722711
  destination := 44540
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 133463
  destination := 6823
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 657751
  destination := 43821
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1182039
  destination := 43889
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 1706327
  destination := 44536
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 526679
  destination := 6830
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 1575255
  destination := 44342
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 1050967
  destination := 39526
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 3
  source := 119
  destination := 63
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 3
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 3
  source := 375
  destination := 223
  witness := ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 3
  source := 383
  destination := 255
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 3
  source := 631
  destination := 223
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 3
  source := 639
  destination := 255
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 3
  source := 887
  destination := 495
  witness := ⟨#[1, 0, 3, 4, 2], #[1, 0, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 3
  source := 895
  destination := 511
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 3
  source := 567
  destination := 187
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 3
  source := 575
  destination := 223
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 3
  source := 823
  destination := 254
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 3
  source := 831
  destination := 495
  witness := ⟨#[0, 4, 1, 2, 3], #[0, 2, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 3
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 3
  source := 319
  destination := 223
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 3
  source := 311
  destination := 187
  witness := ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 4
  source := 2667
  destination := 695
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 4
  source := 2683
  destination := 763
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 4
  source := 19323
  destination := 6007
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 4
  source := 635
  destination := 635
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 4
  source := 17275
  destination := 5943
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (0, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (534157) 67108864, #[(⟨5, 187, 0, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 187, 0, 3, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 695, 0, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 5, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02078, maskMove0), (EN.Certificate.SharedKeys.v05252, maskMove1), (EN.Certificate.SharedKeys.v06428, maskMove2), (EN.Certificate.SharedKeys.v07526, maskMove3), (EN.Certificate.SharedKeys.v08932, maskMove4), (EN.Certificate.SharedKeys.v08673, maskMove5), (EN.Certificate.SharedKeys.v09193, maskMove6), (EN.Certificate.SharedKeys.v12033, maskMove7), (EN.Certificate.SharedKeys.v12152, maskMove8), (EN.Certificate.SharedKeys.v09895, maskMove9), (EN.Certificate.SharedKeys.v12660, maskMove10), (EN.Certificate.SharedKeys.v11038, maskMove11), (EN.Certificate.SharedKeys.v13429, maskMove12), (EN.Certificate.SharedKeys.v13474, maskMove13), (EN.Certificate.SharedKeys.v13677, maskMove14), (EN.Certificate.SharedKeys.v13981, maskMove15), (EN.Certificate.SharedKeys.v14257, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (0, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-54677) 2097152, #[(⟨5, 187, 0, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 187, 0, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 758, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5948, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 5, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02073, maskMove0), (EN.Certificate.SharedKeys.v05837, maskMove17), (EN.Certificate.SharedKeys.v06678, maskMove18), (EN.Certificate.SharedKeys.v08673, maskMove5), (EN.Certificate.SharedKeys.v09193, maskMove6), (EN.Certificate.SharedKeys.v08724, maskMove19), (EN.Certificate.SharedKeys.v09235, maskMove20), (EN.Certificate.SharedKeys.v12033, maskMove7), (EN.Certificate.SharedKeys.v12152, maskMove8), (EN.Certificate.SharedKeys.v12761, maskMove21), (EN.Certificate.SharedKeys.v12889, maskMove22), (EN.Certificate.SharedKeys.v13474, maskMove13), (EN.Certificate.SharedKeys.v13677, maskMove14), (EN.Certificate.SharedKeys.v13530, maskMove23), (EN.Certificate.SharedKeys.v13733, maskMove24), (EN.Certificate.SharedKeys.v13981, maskMove15), (EN.Certificate.SharedKeys.v14257, maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (0, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-2114797) 67108864, #[(⟨5, 187, 0, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 187, 0, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1780, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5948, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 5, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02072, maskMove0), (EN.Certificate.SharedKeys.v08560, maskMove25), (EN.Certificate.SharedKeys.v12344, maskMove26), (EN.Certificate.SharedKeys.v09895, maskMove9), (EN.Certificate.SharedKeys.v12660, maskMove10), (EN.Certificate.SharedKeys.v10001, maskMove27), (EN.Certificate.SharedKeys.v12682, maskMove28), (EN.Certificate.SharedKeys.v11038, maskMove11), (EN.Certificate.SharedKeys.v13429, maskMove12), (EN.Certificate.SharedKeys.v12761, maskMove21), (EN.Certificate.SharedKeys.v12889, maskMove22), (EN.Certificate.SharedKeys.v13474, maskMove13), (EN.Certificate.SharedKeys.v13677, maskMove14), (EN.Certificate.SharedKeys.v13530, maskMove23), (EN.Certificate.SharedKeys.v13733, maskMove24), (EN.Certificate.SharedKeys.v13981, maskMove15), (EN.Certificate.SharedKeys.v14257, maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨695, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-1397213) 67108864, #[(⟨6, 695, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05380, maskMove29), (EN.Certificate.SharedKeys.v16328, maskMove30), (EN.Certificate.SharedKeys.v17006, maskMove31), (EN.Certificate.SharedKeys.v17106, maskMove32), (EN.Certificate.SharedKeys.v18599, maskMove33), (EN.Certificate.SharedKeys.v18191, maskMove34), (EN.Certificate.SharedKeys.v18913, maskMove35), (EN.Certificate.SharedKeys.v22018, maskMove36), (EN.Certificate.SharedKeys.v22643, maskMove37), (EN.Certificate.SharedKeys.v18335, maskMove38), (EN.Certificate.SharedKeys.v22314, maskMove39), (EN.Certificate.SharedKeys.v19253, maskMove40), (EN.Certificate.SharedKeys.v22876, maskMove41), (EN.Certificate.SharedKeys.v25718, maskMove42), (EN.Certificate.SharedKeys.v25950, maskMove43), (EN.Certificate.SharedKeys.v26278, maskMove44), (EN.Certificate.SharedKeys.v26978, maskMove45), (EN.Certificate.SharedKeys.v24184, maskMove46), (EN.Certificate.SharedKeys.v24245, maskMove47), (EN.Certificate.SharedKeys.v24844, maskMove48), (EN.Certificate.SharedKeys.v26468, maskMove49), (EN.Certificate.SharedKeys.v26553, maskMove50), (EN.Certificate.SharedKeys.v26674, maskMove51), (EN.Certificate.SharedKeys.v28251, maskMove52), (EN.Certificate.SharedKeys.v28998, maskMove53), (EN.Certificate.SharedKeys.v27606, maskMove54), (EN.Certificate.SharedKeys.v28429, maskMove55), (EN.Certificate.SharedKeys.v27930, maskMove56), (EN.Certificate.SharedKeys.v29079, maskMove57), (EN.Certificate.SharedKeys.v29198, maskMove58), (EN.Certificate.SharedKeys.v29342, maskMove59), (EN.Certificate.SharedKeys.v29486, maskMove60), (EN.Certificate.SharedKeys.v29655, maskMove61)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨695, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (213459) 16777216, #[(⟨6, 695, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05379, maskMove29), (EN.Certificate.SharedKeys.v16445, maskMove62), (EN.Certificate.SharedKeys.v17006, maskMove31), (EN.Certificate.SharedKeys.v18413, maskMove63), (EN.Certificate.SharedKeys.v18599, maskMove33), (EN.Certificate.SharedKeys.v18478, maskMove64), (EN.Certificate.SharedKeys.v18913, maskMove35), (EN.Certificate.SharedKeys.v22555, maskMove65), (EN.Certificate.SharedKeys.v22643, maskMove37), (EN.Certificate.SharedKeys.v22136, maskMove66), (EN.Certificate.SharedKeys.v22314, maskMove39), (EN.Certificate.SharedKeys.v22792, maskMove67), (EN.Certificate.SharedKeys.v22876, maskMove41), (EN.Certificate.SharedKeys.v25906, maskMove68), (EN.Certificate.SharedKeys.v25950, maskMove43), (EN.Certificate.SharedKeys.v26900, maskMove69), (EN.Certificate.SharedKeys.v26978, maskMove45), (EN.Certificate.SharedKeys.v22237, maskMove70), (EN.Certificate.SharedKeys.v24245, maskMove47), (EN.Certificate.SharedKeys.v25795, maskMove71), (EN.Certificate.SharedKeys.v26468, maskMove49), (EN.Certificate.SharedKeys.v26126, maskMove72), (EN.Certificate.SharedKeys.v26674, maskMove51), (EN.Certificate.SharedKeys.v28952, maskMove73), (EN.Certificate.SharedKeys.v28998, maskMove53), (EN.Certificate.SharedKeys.v28363, maskMove74), (EN.Certificate.SharedKeys.v28429, maskMove55), (EN.Certificate.SharedKeys.v29036, maskMove75), (EN.Certificate.SharedKeys.v29079, maskMove57), (EN.Certificate.SharedKeys.v29264, maskMove76), (EN.Certificate.SharedKeys.v29342, maskMove59), (EN.Certificate.SharedKeys.v29564, maskMove77), (EN.Certificate.SharedKeys.v29655, maskMove61)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨695, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-1096161) 67108864, #[(⟨6, 695, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2923, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05378, maskMove29), (EN.Certificate.SharedKeys.v16886, maskMove78), (EN.Certificate.SharedKeys.v17106, maskMove32), (EN.Certificate.SharedKeys.v18413, maskMove63), (EN.Certificate.SharedKeys.v18599, maskMove33), (EN.Certificate.SharedKeys.v21889, maskMove79), (EN.Certificate.SharedKeys.v22018, maskMove36), (EN.Certificate.SharedKeys.v22555, maskMove65), (EN.Certificate.SharedKeys.v22643, maskMove37), (EN.Certificate.SharedKeys.v19086, maskMove80), (EN.Certificate.SharedKeys.v19253, maskMove40), (EN.Certificate.SharedKeys.v22792, maskMove67), (EN.Certificate.SharedKeys.v22876, maskMove41), (EN.Certificate.SharedKeys.v26212, maskMove81), (EN.Certificate.SharedKeys.v26278, maskMove44), (EN.Certificate.SharedKeys.v26900, maskMove69), (EN.Certificate.SharedKeys.v26978, maskMove45), (EN.Certificate.SharedKeys.v24660, maskMove82), (EN.Certificate.SharedKeys.v24844, maskMove48), (EN.Certificate.SharedKeys.v25795, maskMove71), (EN.Certificate.SharedKeys.v26468, maskMove49), (EN.Certificate.SharedKeys.v28185, maskMove83), (EN.Certificate.SharedKeys.v28251, maskMove52), (EN.Certificate.SharedKeys.v28952, maskMove73), (EN.Certificate.SharedKeys.v28998, maskMove53), (EN.Certificate.SharedKeys.v27864, maskMove84), (EN.Certificate.SharedKeys.v27930, maskMove56), (EN.Certificate.SharedKeys.v29036, maskMove75), (EN.Certificate.SharedKeys.v29079, maskMove57), (EN.Certificate.SharedKeys.v29408, maskMove85), (EN.Certificate.SharedKeys.v29486, maskMove60), (EN.Certificate.SharedKeys.v29564, maskMove77), (EN.Certificate.SharedKeys.v29655, maskMove61)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨695, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-531397) 33554432, #[(⟨6, 695, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 5, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6823, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05377, maskMove29), (EN.Certificate.SharedKeys.v17958, maskMove86), (EN.Certificate.SharedKeys.v18191, maskMove34), (EN.Certificate.SharedKeys.v18478, maskMove64), (EN.Certificate.SharedKeys.v18913, maskMove35), (EN.Certificate.SharedKeys.v21889, maskMove79), (EN.Certificate.SharedKeys.v22018, maskMove36), (EN.Certificate.SharedKeys.v22555, maskMove65), (EN.Certificate.SharedKeys.v22643, maskMove37), (EN.Certificate.SharedKeys.v25687, maskMove87), (EN.Certificate.SharedKeys.v25718, maskMove42), (EN.Certificate.SharedKeys.v25906, maskMove68), (EN.Certificate.SharedKeys.v25950, maskMove43), (EN.Certificate.SharedKeys.v26212, maskMove81), (EN.Certificate.SharedKeys.v26278, maskMove44), (EN.Certificate.SharedKeys.v26900, maskMove69), (EN.Certificate.SharedKeys.v26978, maskMove45), (EN.Certificate.SharedKeys.v25992, maskMove88), (EN.Certificate.SharedKeys.v26553, maskMove50), (EN.Certificate.SharedKeys.v26126, maskMove72), (EN.Certificate.SharedKeys.v26674, maskMove51), (EN.Certificate.SharedKeys.v28185, maskMove83), (EN.Certificate.SharedKeys.v28251, maskMove52), (EN.Certificate.SharedKeys.v28952, maskMove73), (EN.Certificate.SharedKeys.v28998, maskMove53), (EN.Certificate.SharedKeys.v29132, maskMove89), (EN.Certificate.SharedKeys.v29198, maskMove58), (EN.Certificate.SharedKeys.v29264, maskMove76), (EN.Certificate.SharedKeys.v29342, maskMove59), (EN.Certificate.SharedKeys.v29408, maskMove85), (EN.Certificate.SharedKeys.v29486, maskMove60), (EN.Certificate.SharedKeys.v29564, maskMove77), (EN.Certificate.SharedKeys.v29655, maskMove61)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨695, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-929421) 33554432, #[(⟨6, 695, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6830, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05376, maskMove29), (EN.Certificate.SharedKeys.v18147, maskMove90), (EN.Certificate.SharedKeys.v18335, maskMove38), (EN.Certificate.SharedKeys.v22136, maskMove66), (EN.Certificate.SharedKeys.v22314, maskMove39), (EN.Certificate.SharedKeys.v19086, maskMove80), (EN.Certificate.SharedKeys.v19253, maskMove40), (EN.Certificate.SharedKeys.v22792, maskMove67), (EN.Certificate.SharedKeys.v22876, maskMove41), (EN.Certificate.SharedKeys.v25687, maskMove87), (EN.Certificate.SharedKeys.v25718, maskMove42), (EN.Certificate.SharedKeys.v25906, maskMove68), (EN.Certificate.SharedKeys.v25950, maskMove43), (EN.Certificate.SharedKeys.v26212, maskMove81), (EN.Certificate.SharedKeys.v26278, maskMove44), (EN.Certificate.SharedKeys.v26900, maskMove69), (EN.Certificate.SharedKeys.v26978, maskMove45), (EN.Certificate.SharedKeys.v27551, maskMove91), (EN.Certificate.SharedKeys.v27606, maskMove54), (EN.Certificate.SharedKeys.v28363, maskMove74), (EN.Certificate.SharedKeys.v28429, maskMove55), (EN.Certificate.SharedKeys.v27864, maskMove84), (EN.Certificate.SharedKeys.v27930, maskMove56), (EN.Certificate.SharedKeys.v29036, maskMove75), (EN.Certificate.SharedKeys.v29079, maskMove57), (EN.Certificate.SharedKeys.v29132, maskMove89), (EN.Certificate.SharedKeys.v29198, maskMove58), (EN.Certificate.SharedKeys.v29264, maskMove76), (EN.Certificate.SharedKeys.v29342, maskMove59), (EN.Certificate.SharedKeys.v29408, maskMove85), (EN.Certificate.SharedKeys.v29486, maskMove60), (EN.Certificate.SharedKeys.v29564, maskMove77), (EN.Certificate.SharedKeys.v29655, maskMove61)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨695, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-496195) 16777216, #[(⟨6, 695, 5, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 5, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39526, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05375, maskMove29), (EN.Certificate.SharedKeys.v21831, maskMove92), (EN.Certificate.SharedKeys.v24184, maskMove46), (EN.Certificate.SharedKeys.v22237, maskMove70), (EN.Certificate.SharedKeys.v24245, maskMove47), (EN.Certificate.SharedKeys.v24660, maskMove82), (EN.Certificate.SharedKeys.v24844, maskMove48), (EN.Certificate.SharedKeys.v25795, maskMove71), (EN.Certificate.SharedKeys.v26468, maskMove49), (EN.Certificate.SharedKeys.v25992, maskMove88), (EN.Certificate.SharedKeys.v26553, maskMove50), (EN.Certificate.SharedKeys.v26126, maskMove72), (EN.Certificate.SharedKeys.v26674, maskMove51), (EN.Certificate.SharedKeys.v28185, maskMove83), (EN.Certificate.SharedKeys.v28251, maskMove52), (EN.Certificate.SharedKeys.v28952, maskMove73), (EN.Certificate.SharedKeys.v28998, maskMove53), (EN.Certificate.SharedKeys.v27551, maskMove91), (EN.Certificate.SharedKeys.v27606, maskMove54), (EN.Certificate.SharedKeys.v28363, maskMove74), (EN.Certificate.SharedKeys.v28429, maskMove55), (EN.Certificate.SharedKeys.v27864, maskMove84), (EN.Certificate.SharedKeys.v27930, maskMove56), (EN.Certificate.SharedKeys.v29036, maskMove75), (EN.Certificate.SharedKeys.v29079, maskMove57), (EN.Certificate.SharedKeys.v29132, maskMove89), (EN.Certificate.SharedKeys.v29198, maskMove58), (EN.Certificate.SharedKeys.v29264, maskMove76), (EN.Certificate.SharedKeys.v29342, maskMove59), (EN.Certificate.SharedKeys.v29408, maskMove85), (EN.Certificate.SharedKeys.v29486, maskMove60), (EN.Certificate.SharedKeys.v29564, maskMove77), (EN.Certificate.SharedKeys.v29655, maskMove61)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 3), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-386481) 33554432, #[(⟨4, 31, 1, 2, #[0, 1, 0, 1]⟩, 1), (⟨4, 31, 1, 2, #[0, 2, 0, 1]⟩, -1), (⟨5, 63, 4, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 223, 4, 6, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 127, 1, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 3, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 223, 4, 6, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 5, 6, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 255, 1, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 511, 2, 3, #[0, 0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00621, maskMove93), (EN.Certificate.SharedKeys.v01691, maskMove94), (EN.Certificate.SharedKeys.v01800, maskMove95), (EN.Certificate.SharedKeys.v03050, maskMove96), (EN.Certificate.SharedKeys.v03383, maskMove97), (EN.Certificate.SharedKeys.v03052, maskMove98), (EN.Certificate.SharedKeys.v03385, maskMove99), (EN.Certificate.SharedKeys.v03628, maskMove100), (EN.Certificate.SharedKeys.v03723, maskMove101)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 3), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-1061501) 67108864, #[(⟨4, 31, 1, 2, #[0, 1, 0, 1]⟩, 1), (⟨4, 31, 1, 2, #[0, 1, 0, 2]⟩, -1), (⟨5, 187, 0, 5, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 4, 6, #[1, 0, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 254, 1, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 495, 5, 6, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 495, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 511, 2, 3, #[0, 0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00618, maskMove93), (EN.Certificate.SharedKeys.v02125, maskMove102), (EN.Certificate.SharedKeys.v02832, maskMove103), (EN.Certificate.SharedKeys.v03052, maskMove98), (EN.Certificate.SharedKeys.v03385, maskMove99), (EN.Certificate.SharedKeys.v03159, maskMove104), (EN.Certificate.SharedKeys.v03541, maskMove105), (EN.Certificate.SharedKeys.v03628, maskMove100), (EN.Certificate.SharedKeys.v03723, maskMove101)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 3), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-974479) 67108864, #[(⟨4, 31, 1, 2, #[0, 1, 0, 1]⟩, 1), (⟨4, 31, 1, 2, #[1, 1, 0, 1]⟩, -1), (⟨5, 63, 1, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 127, 1, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 255, 1, 3, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 255, 1, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 495, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 511, 2, 3, #[0, 0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00628, maskMove93), (EN.Certificate.SharedKeys.v01550, maskMove106), (EN.Certificate.SharedKeys.v01800, maskMove95), (EN.Certificate.SharedKeys.v02827, maskMove107), (EN.Certificate.SharedKeys.v03383, maskMove97), (EN.Certificate.SharedKeys.v02832, maskMove103), (EN.Certificate.SharedKeys.v03385, maskMove99), (EN.Certificate.SharedKeys.v03541, maskMove105), (EN.Certificate.SharedKeys.v03723, maskMove101)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 3), #[0, 1, 0, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-1013223) 33554432, #[(⟨4, 31, 1, 2, #[0, 1, 0, 1]⟩, 1), (⟨4, 31, 1, 2, #[0, 1, 1, 1]⟩, -1), (⟨5, 187, 0, 5, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 223, 4, 6, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 254, 1, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 495, 5, 6, #[1, 0, 0, 0, 1]⟩, -1), (⟨5, 223, 0, 2, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 255, 1, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨5, 495, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 511, 2, 3, #[0, 0, 1, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00619, maskMove93), (EN.Certificate.SharedKeys.v02115, maskMove108), (EN.Certificate.SharedKeys.v02827, maskMove107), (EN.Certificate.SharedKeys.v03050, maskMove96), (EN.Certificate.SharedKeys.v03383, maskMove97), (EN.Certificate.SharedKeys.v03159, maskMove104), (EN.Certificate.SharedKeys.v03541, maskMove105), (EN.Certificate.SharedKeys.v03628, maskMove100), (EN.Certificate.SharedKeys.v03723, maskMove101)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (1, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (526461) 67108864, #[(⟨5, 187, 0, 5, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 187, 0, 5, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 695, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 5, 10, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02116, maskMove0), (EN.Certificate.SharedKeys.v05387, maskMove109), (EN.Certificate.SharedKeys.v06506, maskMove110), (EN.Certificate.SharedKeys.v07508, maskMove3), (EN.Certificate.SharedKeys.v08953, maskMove4), (EN.Certificate.SharedKeys.v08752, maskMove19), (EN.Certificate.SharedKeys.v09263, maskMove20), (EN.Certificate.SharedKeys.v12046, maskMove7), (EN.Certificate.SharedKeys.v12165, maskMove8), (EN.Certificate.SharedKeys.v09994, maskMove27), (EN.Certificate.SharedKeys.v12707, maskMove28), (EN.Certificate.SharedKeys.v11013, maskMove11), (EN.Certificate.SharedKeys.v13431, maskMove111), (EN.Certificate.SharedKeys.v13563, maskMove23), (EN.Certificate.SharedKeys.v13766, maskMove24), (EN.Certificate.SharedKeys.v13995, maskMove15), (EN.Certificate.SharedKeys.v14271, maskMove16)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (1, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-232357) 16777216, #[(⟨5, 187, 0, 5, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 187, 0, 5, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 635, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5911, 1, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 2, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 10, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02125, maskMove0), (EN.Certificate.SharedKeys.v04587, maskMove112), (EN.Certificate.SharedKeys.v06442, maskMove2), (EN.Certificate.SharedKeys.v06506, maskMove110), (EN.Certificate.SharedKeys.v08953, maskMove4), (EN.Certificate.SharedKeys.v06685, maskMove18), (EN.Certificate.SharedKeys.v09199, maskMove6), (EN.Certificate.SharedKeys.v09263, maskMove20), (EN.Certificate.SharedKeys.v12165, maskMove8), (EN.Certificate.SharedKeys.v12398, maskMove26), (EN.Certificate.SharedKeys.v12662, maskMove113), (EN.Certificate.SharedKeys.v12707, maskMove28), (EN.Certificate.SharedKeys.v13431, maskMove111), (EN.Certificate.SharedKeys.v12910, maskMove22), (EN.Certificate.SharedKeys.v13703, maskMove14), (EN.Certificate.SharedKeys.v13766, maskMove24), (EN.Certificate.SharedKeys.v14271, maskMove16)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (1, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-142169) 33554432, #[(⟨5, 187, 0, 5, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 187, 0, 5, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 695, 0, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 5, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 10, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02120, maskMove0), (EN.Certificate.SharedKeys.v05231, maskMove1), (EN.Certificate.SharedKeys.v06442, maskMove2), (EN.Certificate.SharedKeys.v07508, maskMove3), (EN.Certificate.SharedKeys.v08953, maskMove4), (EN.Certificate.SharedKeys.v08680, maskMove5), (EN.Certificate.SharedKeys.v09199, maskMove6), (EN.Certificate.SharedKeys.v12046, maskMove7), (EN.Certificate.SharedKeys.v12165, maskMove8), (EN.Certificate.SharedKeys.v09874, maskMove9), (EN.Certificate.SharedKeys.v12662, maskMove113), (EN.Certificate.SharedKeys.v11013, maskMove11), (EN.Certificate.SharedKeys.v13431, maskMove111), (EN.Certificate.SharedKeys.v13500, maskMove13), (EN.Certificate.SharedKeys.v13703, maskMove14), (EN.Certificate.SharedKeys.v13995, maskMove15), (EN.Certificate.SharedKeys.v14271, maskMove16)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05600
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05616

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 3
  source := 187
  destination := 187
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 4
  source := 8811
  destination := 758
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 8827
  destination := 766
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 4
  source := 9067
  destination := 1781
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 4
  source := 9083
  destination := 1789
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 4
  source := 10859
  destination := 1781
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 10875
  destination := 1789
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 4
  source := 11115
  destination := 5875
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 4
  source := 11131
  destination := 5879
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 4
  source := 25195
  destination := 5948
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 25211
  destination := 5949
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 25451
  destination := 6010
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 25467
  destination := 6011
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 4
  source := 27243
  destination := 6010
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 27259
  destination := 6011
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 4
  source := 27499
  destination := 6014
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 27515
  destination := 6015
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 4
  source := 17003
  destination := 1780
  witness := ⟨#[3, 1, 2, 4, 0, 5], #[4, 1, 2, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 17019
  destination := 5911
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 17259
  destination := 1885
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 17275
  destination := 5943
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 19051
  destination := 1885
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 19067
  destination := 5943
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 19307
  destination := 2013
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 19323
  destination := 6007
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 3
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 383
  destination := 255
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 2175
  destination := 703
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 2431
  destination := 767
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 8319
  destination := 703
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 4
  source := 8575
  destination := 767
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 4
  source := 10367
  destination := 1759
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 4
  source := 10623
  destination := 1791
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 4
  source := 16511
  destination := 927
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 4
  source := 16767
  destination := 959
  witness := ⟨#[0, 1, 4, 5, 3, 2], #[0, 1, 5, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 4
  source := 18559
  destination := 1887
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 4
  source := 18815
  destination := 1919
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 4
  source := 24703
  destination := 1887
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 4
  source := 24959
  destination := 1919
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 4
  source := 26751
  destination := 2015
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 4
  source := 27007
  destination := 2047
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 4
  source := 8303
  destination := 695
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 4
  source := 8559
  destination := 763
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 4
  source := 10351
  destination := 1751
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 4
  source := 10607
  destination := 1789
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 4
  source := 24687
  destination := 1885
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 4
  source := 24943
  destination := 1917
  witness := ⟨#[0, 1, 5, 3, 4, 2], #[0, 1, 5, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 4
  source := 26735
  destination := 2014
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 4
  source := 26991
  destination := 2046
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 4
  source := 367
  destination := 247
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 4
  source := 2415
  destination := 763
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 4
  source := 16751
  destination := 957
  witness := ⟨#[1, 0, 4, 5, 2, 3], #[1, 0, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 4
  source := 18799
  destination := 1917
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 4
  source := 2159
  destination := 695
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 18543
  destination := 1885
  witness := ⟨#[0, 1, 3, 5, 4, 2], #[0, 1, 5, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 4
  source := 16495
  destination := 923
  witness := ⟨#[0, 1, 4, 5, 2, 3], #[0, 1, 4, 5, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 4
  source := 695
  destination := 695
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 2423
  destination := 2423
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 3447
  destination := 2927
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 18807
  destination := 2939
  witness := ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1, 4, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 19831
  destination := 6895
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 133495
  destination := 6831
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 134519
  destination := 7087
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 149879
  destination := 39535
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 150903
  destination := 39663
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 526711
  destination := 6845
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 527735
  destination := 39543
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 543095
  destination := 7101
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 544119
  destination := 39671
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 657783
  destination := 43823
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 658807
  destination := 43887
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 674167
  destination := 43895
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 675191
  destination := 44015
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1050999
  destination := 41955
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1052023
  destination := 41959
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1067383
  destination := 42223
  witness := ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1068407
  destination := 44007
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1182071
  destination := 44009
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1183095
  destination := 44011
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1198455
  destination := 44463
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 1199479
  destination := 44527
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 1575287
  destination := 44343
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 1576311
  destination := 44471
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 1591671
  destination := 44407
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1592695
  destination := 44535
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 1706359
  destination := 44537
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1707383
  destination := 44539
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1722743
  destination := 44541
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 1723767
  destination := 44543
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 3415
  destination := 2547
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 19799
  destination := 6891
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 134487
  destination := 6893
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 150871
  destination := 39659
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 527703
  destination := 39539
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 544087
  destination := 39667
  witness := ⟨#[0, 2, 1, 5, 4, 6, 3], #[0, 2, 1, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 658775
  destination := 43885
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 675159
  destination := 44014
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 1051991
  destination := 39542
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 1068375
  destination := 43879
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 1183063
  destination := 43893
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 5
  source := 1199447
  destination := 44526
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 5
  source := 1576279
  destination := 44470
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 5
  source := 1592663
  destination := 44534
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 5
  source := 1707351
  destination := 44538
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 5
  source := 1723735
  destination := 44542
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 5
  source := 18775
  destination := 2923
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 5
  source := 149847
  destination := 39527
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 5
  source := 543063
  destination := 7093
  witness := ⟨#[0, 3, 1, 5, 2, 6, 4], #[0, 2, 4, 1, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 5
  source := 674135
  destination := 43894
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 5
  source := 1067351
  destination := 42219
  witness := ⟨#[1, 2, 0, 6, 5, 3, 4], #[2, 0, 1, 5, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 5
  source := 1198423
  destination := 44462
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 5
  source := 1591639
  destination := 44406
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 5
  source := 1722711
  destination := 44540
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 5
  source := 133463
  destination := 6823
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove115 : CheckedMaskMove where
  level := 5
  source := 657751
  destination := 43821
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove116 : CheckedMaskMove where
  level := 5
  source := 1182039
  destination := 43889
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove117 : CheckedMaskMove where
  level := 5
  source := 1706327
  destination := 44536
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove118 : CheckedMaskMove where
  level := 5
  source := 526679
  destination := 6830
  witness := ⟨#[0, 3, 2, 4, 1, 6, 5], #[0, 4, 2, 1, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove119 : CheckedMaskMove where
  level := 5
  source := 1575255
  destination := 44342
  witness := ⟨#[0, 3, 2, 5, 4, 6, 1], #[0, 6, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove120 : CheckedMaskMove where
  level := 5
  source := 1050967
  destination := 39526
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove121 : CheckedMaskMove where
  level := 4
  source := 2667
  destination := 695
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove122 : CheckedMaskMove where
  level := 4
  source := 2683
  destination := 763
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove123 : CheckedMaskMove where
  level := 4
  source := 2923
  destination := 955
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove124 : CheckedMaskMove where
  level := 4
  source := 2939
  destination := 1783
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove125 : CheckedMaskMove where
  level := 4
  source := 19323
  destination := 6007
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove126 : CheckedMaskMove where
  level := 4
  source := 635
  destination := 635
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove127 : CheckedMaskMove where
  level := 4
  source := 891
  destination := 763
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove128 : CheckedMaskMove where
  level := 4
  source := 17275
  destination := 5943
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove129 : CheckedMaskMove where
  level := 4
  source := 875
  destination := 695
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (1, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-2056387) 67108864, #[(⟨5, 187, 0, 5, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 187, 0, 5, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 758, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5948, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 5, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 10, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02115, maskMove0), (EN.Certificate.SharedKeys.v05843, maskMove1), (EN.Certificate.SharedKeys.v06685, maskMove2), (EN.Certificate.SharedKeys.v08680, maskMove3), (EN.Certificate.SharedKeys.v09199, maskMove4), (EN.Certificate.SharedKeys.v08752, maskMove5), (EN.Certificate.SharedKeys.v09263, maskMove6), (EN.Certificate.SharedKeys.v12046, maskMove7), (EN.Certificate.SharedKeys.v12165, maskMove8), (EN.Certificate.SharedKeys.v12782, maskMove9), (EN.Certificate.SharedKeys.v12910, maskMove10), (EN.Certificate.SharedKeys.v13500, maskMove11), (EN.Certificate.SharedKeys.v13703, maskMove12), (EN.Certificate.SharedKeys.v13563, maskMove13), (EN.Certificate.SharedKeys.v13766, maskMove14), (EN.Certificate.SharedKeys.v13995, maskMove15), (EN.Certificate.SharedKeys.v14271, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (1, 3), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (18637) 8388608, #[(⟨5, 187, 0, 5, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 187, 0, 5, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1780, 6, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 2, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 3, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 5, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 10, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02114, maskMove0), (EN.Certificate.SharedKeys.v08627, maskMove17), (EN.Certificate.SharedKeys.v12398, maskMove18), (EN.Certificate.SharedKeys.v09874, maskMove19), (EN.Certificate.SharedKeys.v12662, maskMove20), (EN.Certificate.SharedKeys.v09994, maskMove21), (EN.Certificate.SharedKeys.v12707, maskMove22), (EN.Certificate.SharedKeys.v11013, maskMove23), (EN.Certificate.SharedKeys.v13431, maskMove24), (EN.Certificate.SharedKeys.v12782, maskMove9), (EN.Certificate.SharedKeys.v12910, maskMove10), (EN.Certificate.SharedKeys.v13500, maskMove11), (EN.Certificate.SharedKeys.v13703, maskMove12), (EN.Certificate.SharedKeys.v13563, maskMove13), (EN.Certificate.SharedKeys.v13766, maskMove14), (EN.Certificate.SharedKeys.v13995, maskMove15), (EN.Certificate.SharedKeys.v14271, maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨63, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-389061) 33554432, #[(⟨5, 63, 4, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 63, 4, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 127, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 255, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 767, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 703, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1759, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1791, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 927, 7, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 959, 7, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2015, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1919, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2047, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01691, maskMove25), (EN.Certificate.SharedKeys.v04206, maskMove26), (EN.Certificate.SharedKeys.v04445, maskMove27), (EN.Certificate.SharedKeys.v05804, maskMove28), (EN.Certificate.SharedKeys.v06981, maskMove29), (EN.Certificate.SharedKeys.v05806, maskMove30), (EN.Certificate.SharedKeys.v06983, maskMove31), (EN.Certificate.SharedKeys.v08530, maskMove32), (EN.Certificate.SharedKeys.v09477, maskMove33), (EN.Certificate.SharedKeys.v07392, maskMove34), (EN.Certificate.SharedKeys.v08049, maskMove35), (EN.Certificate.SharedKeys.v10186, maskMove36), (EN.Certificate.SharedKeys.v10899, maskMove37), (EN.Certificate.SharedKeys.v10188, maskMove38), (EN.Certificate.SharedKeys.v10901, maskMove39), (EN.Certificate.SharedKeys.v11477, maskMove40), (EN.Certificate.SharedKeys.v11758, maskMove41)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨63, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-32357) 33554432, #[(⟨5, 63, 4, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 63, 4, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 695, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 703, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1751, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1759, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1791, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2014, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2046, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01683, maskMove25), (EN.Certificate.SharedKeys.v05386, maskMove42), (EN.Certificate.SharedKeys.v05806, maskMove30), (EN.Certificate.SharedKeys.v06603, maskMove43), (EN.Certificate.SharedKeys.v06983, maskMove31), (EN.Certificate.SharedKeys.v08456, maskMove44), (EN.Certificate.SharedKeys.v08530, maskMove32), (EN.Certificate.SharedKeys.v09327, maskMove45), (EN.Certificate.SharedKeys.v09477, maskMove33), (EN.Certificate.SharedKeys.v09991, maskMove46), (EN.Certificate.SharedKeys.v10188, maskMove38), (EN.Certificate.SharedKeys.v10666, maskMove47), (EN.Certificate.SharedKeys.v10901, maskMove39), (EN.Certificate.SharedKeys.v11252, maskMove48), (EN.Certificate.SharedKeys.v11477, maskMove40), (EN.Certificate.SharedKeys.v11603, maskMove49), (EN.Certificate.SharedKeys.v11758, maskMove41)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨63, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-511987) 67108864, #[(⟨5, 63, 4, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 63, 4, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 247, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 255, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 767, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1791, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 957, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 7, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1917, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01687, maskMove25), (EN.Certificate.SharedKeys.v04282, maskMove50), (EN.Certificate.SharedKeys.v04445, maskMove27), (EN.Certificate.SharedKeys.v06601, maskMove51), (EN.Certificate.SharedKeys.v06981, maskMove29), (EN.Certificate.SharedKeys.v06603, maskMove43), (EN.Certificate.SharedKeys.v06983, maskMove31), (EN.Certificate.SharedKeys.v09327, maskMove45), (EN.Certificate.SharedKeys.v09477, maskMove33), (EN.Certificate.SharedKeys.v07686, maskMove52), (EN.Certificate.SharedKeys.v08049, maskMove35), (EN.Certificate.SharedKeys.v10664, maskMove53), (EN.Certificate.SharedKeys.v10899, maskMove37), (EN.Certificate.SharedKeys.v10666, maskMove47), (EN.Certificate.SharedKeys.v10901, maskMove39), (EN.Certificate.SharedKeys.v11603, maskMove49), (EN.Certificate.SharedKeys.v11758, maskMove41)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨63, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-1448833) 67108864, #[(⟨5, 63, 4, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 63, 4, 5, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 695, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1751, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1759, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 763, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 767, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1789, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1791, 6, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01684, maskMove25), (EN.Certificate.SharedKeys.v05384, maskMove54), (EN.Certificate.SharedKeys.v05804, maskMove28), (EN.Certificate.SharedKeys.v06601, maskMove51), (EN.Certificate.SharedKeys.v06981, maskMove29), (EN.Certificate.SharedKeys.v08456, maskMove44), (EN.Certificate.SharedKeys.v08530, maskMove32), (EN.Certificate.SharedKeys.v09327, maskMove45), (EN.Certificate.SharedKeys.v09477, maskMove33), (EN.Certificate.SharedKeys.v09989, maskMove55), (EN.Certificate.SharedKeys.v10186, maskMove36), (EN.Certificate.SharedKeys.v10664, maskMove53), (EN.Certificate.SharedKeys.v10899, maskMove37), (EN.Certificate.SharedKeys.v11252, maskMove48), (EN.Certificate.SharedKeys.v11477, maskMove40), (EN.Certificate.SharedKeys.v11603, maskMove49), (EN.Certificate.SharedKeys.v11758, maskMove41)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨63, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-43155) 8388608, #[(⟨5, 63, 4, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 63, 4, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 923, 7, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 927, 7, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1885, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 957, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 959, 7, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1917, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1919, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1887, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2014, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2015, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1917, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1919, 6, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 2046, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2047, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01682, maskMove25), (EN.Certificate.SharedKeys.v07197, maskMove56), (EN.Certificate.SharedKeys.v07392, maskMove34), (EN.Certificate.SharedKeys.v07686, maskMove52), (EN.Certificate.SharedKeys.v08049, maskMove35), (EN.Certificate.SharedKeys.v09989, maskMove55), (EN.Certificate.SharedKeys.v10186, maskMove36), (EN.Certificate.SharedKeys.v10664, maskMove53), (EN.Certificate.SharedKeys.v10899, maskMove37), (EN.Certificate.SharedKeys.v09991, maskMove46), (EN.Certificate.SharedKeys.v10188, maskMove38), (EN.Certificate.SharedKeys.v10666, maskMove47), (EN.Certificate.SharedKeys.v10901, maskMove39), (EN.Certificate.SharedKeys.v11252, maskMove48), (EN.Certificate.SharedKeys.v11477, maskMove40), (EN.Certificate.SharedKeys.v11603, maskMove49), (EN.Certificate.SharedKeys.v11758, maskMove41)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨695, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-156851) 33554432, #[(⟨6, 695, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2423, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05387, maskMove57), (EN.Certificate.SharedKeys.v16329, maskMove58), (EN.Certificate.SharedKeys.v17007, maskMove59), (EN.Certificate.SharedKeys.v17105, maskMove60), (EN.Certificate.SharedKeys.v18601, maskMove61), (EN.Certificate.SharedKeys.v18192, maskMove62), (EN.Certificate.SharedKeys.v18914, maskMove63), (EN.Certificate.SharedKeys.v22019, maskMove64), (EN.Certificate.SharedKeys.v22645, maskMove65), (EN.Certificate.SharedKeys.v18334, maskMove66), (EN.Certificate.SharedKeys.v22312, maskMove67), (EN.Certificate.SharedKeys.v19252, maskMove68), (EN.Certificate.SharedKeys.v22874, maskMove69), (EN.Certificate.SharedKeys.v25721, maskMove70), (EN.Certificate.SharedKeys.v25953, maskMove71), (EN.Certificate.SharedKeys.v26277, maskMove72), (EN.Certificate.SharedKeys.v26979, maskMove73), (EN.Certificate.SharedKeys.v24188, maskMove74), (EN.Certificate.SharedKeys.v24250, maskMove75), (EN.Certificate.SharedKeys.v24843, maskMove76), (EN.Certificate.SharedKeys.v26474, maskMove77), (EN.Certificate.SharedKeys.v26560, maskMove78), (EN.Certificate.SharedKeys.v26681, maskMove79), (EN.Certificate.SharedKeys.v28252, maskMove80), (EN.Certificate.SharedKeys.v28999, maskMove81), (EN.Certificate.SharedKeys.v27605, maskMove82), (EN.Certificate.SharedKeys.v28428, maskMove83), (EN.Certificate.SharedKeys.v27929, maskMove84), (EN.Certificate.SharedKeys.v29079, maskMove85), (EN.Certificate.SharedKeys.v29199, maskMove86), (EN.Certificate.SharedKeys.v29343, maskMove87), (EN.Certificate.SharedKeys.v29487, maskMove88), (EN.Certificate.SharedKeys.v29656, maskMove89)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨695, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-130317) 67108864, #[(⟨6, 695, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05386, maskMove57), (EN.Certificate.SharedKeys.v16449, maskMove90), (EN.Certificate.SharedKeys.v17007, maskMove59), (EN.Certificate.SharedKeys.v18417, maskMove91), (EN.Certificate.SharedKeys.v18601, maskMove61), (EN.Certificate.SharedKeys.v18482, maskMove92), (EN.Certificate.SharedKeys.v18914, maskMove63), (EN.Certificate.SharedKeys.v22559, maskMove93), (EN.Certificate.SharedKeys.v22645, maskMove65), (EN.Certificate.SharedKeys.v22135, maskMove94), (EN.Certificate.SharedKeys.v22312, maskMove67), (EN.Certificate.SharedKeys.v22790, maskMove95), (EN.Certificate.SharedKeys.v22874, maskMove69), (EN.Certificate.SharedKeys.v25909, maskMove96), (EN.Certificate.SharedKeys.v25953, maskMove71), (EN.Certificate.SharedKeys.v26901, maskMove97), (EN.Certificate.SharedKeys.v26979, maskMove73), (EN.Certificate.SharedKeys.v22242, maskMove98), (EN.Certificate.SharedKeys.v24250, maskMove75), (EN.Certificate.SharedKeys.v25800, maskMove99), (EN.Certificate.SharedKeys.v26474, maskMove77), (EN.Certificate.SharedKeys.v26131, maskMove100), (EN.Certificate.SharedKeys.v26681, maskMove79), (EN.Certificate.SharedKeys.v28953, maskMove101), (EN.Certificate.SharedKeys.v28999, maskMove81), (EN.Certificate.SharedKeys.v28362, maskMove102), (EN.Certificate.SharedKeys.v28428, maskMove83), (EN.Certificate.SharedKeys.v29036, maskMove103), (EN.Certificate.SharedKeys.v29079, maskMove85), (EN.Certificate.SharedKeys.v29265, maskMove104), (EN.Certificate.SharedKeys.v29343, maskMove87), (EN.Certificate.SharedKeys.v29565, maskMove105), (EN.Certificate.SharedKeys.v29656, maskMove89)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨695, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (320607) 33554432, #[(⟨6, 695, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2923, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6891, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6895, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05385, maskMove57), (EN.Certificate.SharedKeys.v16881, maskMove106), (EN.Certificate.SharedKeys.v17105, maskMove60), (EN.Certificate.SharedKeys.v18417, maskMove91), (EN.Certificate.SharedKeys.v18601, maskMove61), (EN.Certificate.SharedKeys.v21890, maskMove107), (EN.Certificate.SharedKeys.v22019, maskMove64), (EN.Certificate.SharedKeys.v22559, maskMove93), (EN.Certificate.SharedKeys.v22645, maskMove65), (EN.Certificate.SharedKeys.v19085, maskMove108), (EN.Certificate.SharedKeys.v19252, maskMove68), (EN.Certificate.SharedKeys.v22790, maskMove95), (EN.Certificate.SharedKeys.v22874, maskMove69), (EN.Certificate.SharedKeys.v26211, maskMove109), (EN.Certificate.SharedKeys.v26277, maskMove72), (EN.Certificate.SharedKeys.v26901, maskMove97), (EN.Certificate.SharedKeys.v26979, maskMove73), (EN.Certificate.SharedKeys.v24656, maskMove110), (EN.Certificate.SharedKeys.v24843, maskMove76), (EN.Certificate.SharedKeys.v25800, maskMove99), (EN.Certificate.SharedKeys.v26474, maskMove77), (EN.Certificate.SharedKeys.v28186, maskMove111), (EN.Certificate.SharedKeys.v28252, maskMove80), (EN.Certificate.SharedKeys.v28953, maskMove101), (EN.Certificate.SharedKeys.v28999, maskMove81), (EN.Certificate.SharedKeys.v27863, maskMove112), (EN.Certificate.SharedKeys.v27929, maskMove84), (EN.Certificate.SharedKeys.v29036, maskMove103), (EN.Certificate.SharedKeys.v29079, maskMove85), (EN.Certificate.SharedKeys.v29409, maskMove113), (EN.Certificate.SharedKeys.v29487, maskMove88), (EN.Certificate.SharedKeys.v29565, maskMove105), (EN.Certificate.SharedKeys.v29656, maskMove89)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨695, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-516589) 33554432, #[(⟨6, 695, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6823, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6831, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6893, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39527, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39535, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39659, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39663, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05384, maskMove57), (EN.Certificate.SharedKeys.v17959, maskMove114), (EN.Certificate.SharedKeys.v18192, maskMove62), (EN.Certificate.SharedKeys.v18482, maskMove92), (EN.Certificate.SharedKeys.v18914, maskMove63), (EN.Certificate.SharedKeys.v21890, maskMove107), (EN.Certificate.SharedKeys.v22019, maskMove64), (EN.Certificate.SharedKeys.v22559, maskMove93), (EN.Certificate.SharedKeys.v22645, maskMove65), (EN.Certificate.SharedKeys.v25690, maskMove115), (EN.Certificate.SharedKeys.v25721, maskMove70), (EN.Certificate.SharedKeys.v25909, maskMove96), (EN.Certificate.SharedKeys.v25953, maskMove71), (EN.Certificate.SharedKeys.v26211, maskMove109), (EN.Certificate.SharedKeys.v26277, maskMove72), (EN.Certificate.SharedKeys.v26901, maskMove97), (EN.Certificate.SharedKeys.v26979, maskMove73), (EN.Certificate.SharedKeys.v25997, maskMove116), (EN.Certificate.SharedKeys.v26560, maskMove78), (EN.Certificate.SharedKeys.v26131, maskMove100), (EN.Certificate.SharedKeys.v26681, maskMove79), (EN.Certificate.SharedKeys.v28186, maskMove111), (EN.Certificate.SharedKeys.v28252, maskMove80), (EN.Certificate.SharedKeys.v28953, maskMove101), (EN.Certificate.SharedKeys.v28999, maskMove81), (EN.Certificate.SharedKeys.v29133, maskMove117), (EN.Certificate.SharedKeys.v29199, maskMove86), (EN.Certificate.SharedKeys.v29265, maskMove104), (EN.Certificate.SharedKeys.v29343, maskMove87), (EN.Certificate.SharedKeys.v29409, maskMove113), (EN.Certificate.SharedKeys.v29487, maskMove88), (EN.Certificate.SharedKeys.v29565, maskMove105), (EN.Certificate.SharedKeys.v29656, maskMove89)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨695, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (271589) 67108864, #[(⟨6, 695, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 5, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6830, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6845, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7093, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7101, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43821, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43823, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43895, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05383, maskMove57), (EN.Certificate.SharedKeys.v18153, maskMove118), (EN.Certificate.SharedKeys.v18334, maskMove66), (EN.Certificate.SharedKeys.v22135, maskMove94), (EN.Certificate.SharedKeys.v22312, maskMove67), (EN.Certificate.SharedKeys.v19085, maskMove108), (EN.Certificate.SharedKeys.v19252, maskMove68), (EN.Certificate.SharedKeys.v22790, maskMove95), (EN.Certificate.SharedKeys.v22874, maskMove69), (EN.Certificate.SharedKeys.v25690, maskMove115), (EN.Certificate.SharedKeys.v25721, maskMove70), (EN.Certificate.SharedKeys.v25909, maskMove96), (EN.Certificate.SharedKeys.v25953, maskMove71), (EN.Certificate.SharedKeys.v26211, maskMove109), (EN.Certificate.SharedKeys.v26277, maskMove72), (EN.Certificate.SharedKeys.v26901, maskMove97), (EN.Certificate.SharedKeys.v26979, maskMove73), (EN.Certificate.SharedKeys.v27550, maskMove119), (EN.Certificate.SharedKeys.v27605, maskMove82), (EN.Certificate.SharedKeys.v28362, maskMove102), (EN.Certificate.SharedKeys.v28428, maskMove83), (EN.Certificate.SharedKeys.v27863, maskMove112), (EN.Certificate.SharedKeys.v27929, maskMove84), (EN.Certificate.SharedKeys.v29036, maskMove103), (EN.Certificate.SharedKeys.v29079, maskMove85), (EN.Certificate.SharedKeys.v29133, maskMove117), (EN.Certificate.SharedKeys.v29199, maskMove86), (EN.Certificate.SharedKeys.v29265, maskMove104), (EN.Certificate.SharedKeys.v29343, maskMove87), (EN.Certificate.SharedKeys.v29409, maskMove113), (EN.Certificate.SharedKeys.v29487, maskMove88), (EN.Certificate.SharedKeys.v29565, maskMove105), (EN.Certificate.SharedKeys.v29656, maskMove89)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨695, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (170065) 33554432, #[(⟨6, 695, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 695, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39526, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42219, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44007, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43893, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44462, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44463, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44470, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44406, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44534, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44538, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44540, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44542, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44543, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05382, maskMove57), (EN.Certificate.SharedKeys.v21836, maskMove120), (EN.Certificate.SharedKeys.v24188, maskMove74), (EN.Certificate.SharedKeys.v22242, maskMove98), (EN.Certificate.SharedKeys.v24250, maskMove75), (EN.Certificate.SharedKeys.v24656, maskMove110), (EN.Certificate.SharedKeys.v24843, maskMove76), (EN.Certificate.SharedKeys.v25800, maskMove99), (EN.Certificate.SharedKeys.v26474, maskMove77), (EN.Certificate.SharedKeys.v25997, maskMove116), (EN.Certificate.SharedKeys.v26560, maskMove78), (EN.Certificate.SharedKeys.v26131, maskMove100), (EN.Certificate.SharedKeys.v26681, maskMove79), (EN.Certificate.SharedKeys.v28186, maskMove111), (EN.Certificate.SharedKeys.v28252, maskMove80), (EN.Certificate.SharedKeys.v28953, maskMove101), (EN.Certificate.SharedKeys.v28999, maskMove81), (EN.Certificate.SharedKeys.v27550, maskMove119), (EN.Certificate.SharedKeys.v27605, maskMove82), (EN.Certificate.SharedKeys.v28362, maskMove102), (EN.Certificate.SharedKeys.v28428, maskMove83), (EN.Certificate.SharedKeys.v27863, maskMove112), (EN.Certificate.SharedKeys.v27929, maskMove84), (EN.Certificate.SharedKeys.v29036, maskMove103), (EN.Certificate.SharedKeys.v29079, maskMove85), (EN.Certificate.SharedKeys.v29133, maskMove117), (EN.Certificate.SharedKeys.v29199, maskMove86), (EN.Certificate.SharedKeys.v29265, maskMove104), (EN.Certificate.SharedKeys.v29343, maskMove87), (EN.Certificate.SharedKeys.v29409, maskMove113), (EN.Certificate.SharedKeys.v29487, maskMove88), (EN.Certificate.SharedKeys.v29565, maskMove105), (EN.Certificate.SharedKeys.v29656, maskMove89)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 4), (0, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-755223) 67108864, #[(⟨5, 187, 3, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 187, 3, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 695, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5879, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6014, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02158, maskMove0), (EN.Certificate.SharedKeys.v05394, maskMove121), (EN.Certificate.SharedKeys.v06555, maskMove122), (EN.Certificate.SharedKeys.v07563, maskMove123), (EN.Certificate.SharedKeys.v09006, maskMove124), (EN.Certificate.SharedKeys.v08766, maskMove5), (EN.Certificate.SharedKeys.v09276, maskMove6), (EN.Certificate.SharedKeys.v12065, maskMove7), (EN.Certificate.SharedKeys.v12184, maskMove8), (EN.Certificate.SharedKeys.v10036, maskMove21), (EN.Certificate.SharedKeys.v12714, maskMove22), (EN.Certificate.SharedKeys.v11070, maskMove23), (EN.Certificate.SharedKeys.v13446, maskMove125), (EN.Certificate.SharedKeys.v13570, maskMove13), (EN.Certificate.SharedKeys.v13773, maskMove14), (EN.Certificate.SharedKeys.v14009, maskMove15), (EN.Certificate.SharedKeys.v14285, maskMove16)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 4), (0, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (63943) 33554432, #[(⟨5, 187, 3, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 187, 3, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 635, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5911, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02163, maskMove0), (EN.Certificate.SharedKeys.v04600, maskMove126), (EN.Certificate.SharedKeys.v06554, maskMove127), (EN.Certificate.SharedKeys.v06555, maskMove122), (EN.Certificate.SharedKeys.v09006, maskMove124), (EN.Certificate.SharedKeys.v06744, maskMove2), (EN.Certificate.SharedKeys.v09274, maskMove4), (EN.Certificate.SharedKeys.v09276, maskMove6), (EN.Certificate.SharedKeys.v12184, maskMove8), (EN.Certificate.SharedKeys.v12338, maskMove18), (EN.Certificate.SharedKeys.v12713, maskMove128), (EN.Certificate.SharedKeys.v12714, maskMove22), (EN.Certificate.SharedKeys.v13446, maskMove125), (EN.Certificate.SharedKeys.v12931, maskMove10), (EN.Certificate.SharedKeys.v13771, maskMove12), (EN.Certificate.SharedKeys.v13773, maskMove14), (EN.Certificate.SharedKeys.v14285, maskMove16)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 4), (0, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-1257561) 67108864, #[(⟨5, 187, 3, 3, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 187, 3, 3, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 695, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5875, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02159, maskMove0), (EN.Certificate.SharedKeys.v05392, maskMove129), (EN.Certificate.SharedKeys.v06554, maskMove127), (EN.Certificate.SharedKeys.v07563, maskMove123), (EN.Certificate.SharedKeys.v09006, maskMove124), (EN.Certificate.SharedKeys.v08764, maskMove3), (EN.Certificate.SharedKeys.v09274, maskMove4), (EN.Certificate.SharedKeys.v12065, maskMove7), (EN.Certificate.SharedKeys.v12184, maskMove8), (EN.Certificate.SharedKeys.v10035, maskMove19), (EN.Certificate.SharedKeys.v12713, maskMove128), (EN.Certificate.SharedKeys.v11070, maskMove23), (EN.Certificate.SharedKeys.v13446, maskMove125), (EN.Certificate.SharedKeys.v13568, maskMove11), (EN.Certificate.SharedKeys.v13771, maskMove12), (EN.Certificate.SharedKeys.v14009, maskMove15), (EN.Certificate.SharedKeys.v14285, maskMove16)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05616
end
