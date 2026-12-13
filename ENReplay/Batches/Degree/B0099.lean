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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P002
public import ENReplay.Keys.P004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
public import ENReplay.Keys.P010
public import ENReplay.Keys.P011
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P022
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P034
public import ENReplay.Keys.P037
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P041
public import ENReplay.Keys.P044
public import ENReplay.Keys.P045
public import ENReplay.Keys.P050
public import ENReplay.Keys.P051
public import ENReplay.Keys.P052

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows06336

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 4
  source := 758
  destination := 758
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 5
  source := 133590
  destination := 6823
  witness := ⟨#[1, 2, 3, 0, 4, 5, 6], #[3, 0, 1, 2, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 133622
  destination := 6894
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 134614
  destination := 6894
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 134646
  destination := 7150
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 149974
  destination := 39654
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 150006
  destination := 39662
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 150998
  destination := 39662
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 151030
  destination := 39918
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 657878
  destination := 43889
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 657910
  destination := 43894
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 658902
  destination := 44012
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 658934
  destination := 44014
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 674262
  destination := 48044
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 674294
  destination := 48045
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 675286
  destination := 48108
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 675318
  destination := 48109
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1182166
  destination := 43889
  witness := ⟨#[2, 0, 5, 1, 6, 3, 4], #[1, 3, 0, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1182198
  destination := 44012
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1183190
  destination := 43894
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1183222
  destination := 44014
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1198550
  destination := 48044
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1198582
  destination := 48108
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1199574
  destination := 48045
  witness := ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1199606
  destination := 48109
  witness := ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1706454
  destination := 48564
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1706486
  destination := 48565
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1707478
  destination := 48565
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1707510
  destination := 48567
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1722838
  destination := 48572
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1722870
  destination := 48573
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1723862
  destination := 48573
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1723894
  destination := 48575
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 526806
  destination := 39532
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 526838
  destination := 39548
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 527830
  destination := 41964
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 527862
  destination := 41966
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 543190
  destination := 43889
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 543222
  destination := 43894
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 544214
  destination := 44012
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 544246
  destination := 44014
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1575382
  destination := 48560
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1575414
  destination := 48561
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1576406
  destination := 48561
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1576438
  destination := 48563
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1591766
  destination := 48564
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1591798
  destination := 48565
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1592790
  destination := 48565
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1592822
  destination := 48567
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[1, 0, 3, 2], #[1, 0, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 3
  source := 311
  destination := 187
  witness := ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 3
  source := 319
  destination := 223
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 3
  source := 375
  destination := 223
  witness := ⟨#[2, 0, 1, 3, 4], #[1, 2, 0, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 3
  source := 383
  destination := 255
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 3
  source := 823
  destination := 254
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 3
  source := 831
  destination := 495
  witness := ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 3
  source := 887
  destination := 495
  witness := ⟨#[3, 0, 2, 1, 4], #[1, 3, 2, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 3
  source := 895
  destination := 511
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 3
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 3
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 3
  source := 575
  destination := 223
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 3
  source := 639
  destination := 255
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 3
  source := 187
  destination := 187
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 8811
  destination := 758
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 8827
  destination := 766
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 9067
  destination := 1781
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 9083
  destination := 1789
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 10859
  destination := 1781
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 10875
  destination := 1789
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 11115
  destination := 5875
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 11131
  destination := 5879
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 25195
  destination := 5948
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 25211
  destination := 5949
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 25451
  destination := 6010
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 25467
  destination := 6011
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 27243
  destination := 6010
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 27259
  destination := 6011
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 27499
  destination := 6014
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 27515
  destination := 6015
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 635
  destination := 635
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 891
  destination := 763
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 2683
  destination := 763
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 2939
  destination := 1783
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 17019
  destination := 5911
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 17275
  destination := 5943
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 19067
  destination := 5943
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 19323
  destination := 6007
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 2667
  destination := 695
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 2923
  destination := 955
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 19051
  destination := 1885
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 19307
  destination := 2013
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 875
  destination := 695
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 17259
  destination := 1885
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 17003
  destination := 1780
  witness := ⟨#[3, 1, 2, 4, 0, 5], #[4, 1, 2, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 758
  destination := 758
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 2550
  destination := 2550
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 3574
  destination := 3054
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 18934
  destination := 6894
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 19958
  destination := 7150
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 134646
  destination := 7150
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 1051126
  destination := 41964
  witness := ⟨#[1, 0, 4, 3, 6, 2, 5], #[1, 0, 5, 3, 2, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 5
  source := 1052150
  destination := 41966
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 5
  source := 1067510
  destination := 44012
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 5
  source := 1068534
  destination := 44014
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 5
  source := 1198582
  destination := 48108
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 5
  source := 1199606
  destination := 48109
  witness := ⟨#[2, 0, 4, 3, 6, 5, 1], #[1, 6, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 5
  source := 1707510
  destination := 48567
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 5
  source := 18902
  destination := 6823
  witness := ⟨#[1, 2, 0, 3, 4, 5, 6], #[2, 0, 1, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 5
  source := 19926
  destination := 6894
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 5
  source := 150998
  destination := 39662
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 5
  source := 1067478
  destination := 43889
  witness := ⟨#[2, 0, 1, 5, 6, 3, 4], #[1, 2, 0, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 5
  source := 1068502
  destination := 43894
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 5
  source := 1198550
  destination := 48044
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 5
  source := 1199574
  destination := 48045
  witness := ⟨#[2, 0, 4, 3, 6, 5, 1], #[1, 6, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 5
  source := 1723862
  destination := 48573
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨758, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-361263) 67108864, #[(⟨6, 758, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6823, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7150, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39654, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39918, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43894, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44012, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44014, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48044, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48045, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48108, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48109, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48564, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48567, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48575, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05843, maskMove0), (EN.Certificate.SharedKeys.v17959, maskMove1), (EN.Certificate.SharedKeys.v18525, maskMove2), (EN.Certificate.SharedKeys.v18525, maskMove3), (EN.Certificate.SharedKeys.v19345, maskMove4), (EN.Certificate.SharedKeys.v22486, maskMove5), (EN.Certificate.SharedKeys.v22582, maskMove6), (EN.Certificate.SharedKeys.v22582, maskMove7), (EN.Certificate.SharedKeys.v23172, maskMove8), (EN.Certificate.SharedKeys.v25997, maskMove9), (EN.Certificate.SharedKeys.v26184, maskMove10), (EN.Certificate.SharedKeys.v26732, maskMove11), (EN.Certificate.SharedKeys.v26864, maskMove12), (EN.Certificate.SharedKeys.v30305, maskMove13), (EN.Certificate.SharedKeys.v30338, maskMove14), (EN.Certificate.SharedKeys.v30752, maskMove15), (EN.Certificate.SharedKeys.v30792, maskMove16), (EN.Certificate.SharedKeys.v25997, maskMove17), (EN.Certificate.SharedKeys.v26732, maskMove18), (EN.Certificate.SharedKeys.v26184, maskMove19), (EN.Certificate.SharedKeys.v26864, maskMove20), (EN.Certificate.SharedKeys.v30305, maskMove21), (EN.Certificate.SharedKeys.v30752, maskMove22), (EN.Certificate.SharedKeys.v30338, maskMove23), (EN.Certificate.SharedKeys.v30792, maskMove24), (EN.Certificate.SharedKeys.v31400, maskMove25), (EN.Certificate.SharedKeys.v31455, maskMove26), (EN.Certificate.SharedKeys.v31455, maskMove27), (EN.Certificate.SharedKeys.v31509, maskMove28), (EN.Certificate.SharedKeys.v31533, maskMove29), (EN.Certificate.SharedKeys.v31577, maskMove30), (EN.Certificate.SharedKeys.v31577, maskMove31), (EN.Certificate.SharedKeys.v31619, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨758, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-1397283) 67108864, #[(⟨6, 758, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39532, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48563, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48567, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48567, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48575, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05842, maskMove0), (EN.Certificate.SharedKeys.v21908, maskMove33), (EN.Certificate.SharedKeys.v22332, maskMove34), (EN.Certificate.SharedKeys.v24272, maskMove35), (EN.Certificate.SharedKeys.v24337, maskMove36), (EN.Certificate.SharedKeys.v25985, maskMove37), (EN.Certificate.SharedKeys.v26165, maskMove38), (EN.Certificate.SharedKeys.v26722, maskMove39), (EN.Certificate.SharedKeys.v26854, maskMove40), (EN.Certificate.SharedKeys.v25997, maskMove9), (EN.Certificate.SharedKeys.v26184, maskMove10), (EN.Certificate.SharedKeys.v26732, maskMove11), (EN.Certificate.SharedKeys.v26864, maskMove12), (EN.Certificate.SharedKeys.v30305, maskMove13), (EN.Certificate.SharedKeys.v30338, maskMove14), (EN.Certificate.SharedKeys.v30752, maskMove15), (EN.Certificate.SharedKeys.v30792, maskMove16), (EN.Certificate.SharedKeys.v31302, maskMove41), (EN.Certificate.SharedKeys.v31334, maskMove42), (EN.Certificate.SharedKeys.v31334, maskMove43), (EN.Certificate.SharedKeys.v31368, maskMove44), (EN.Certificate.SharedKeys.v31394, maskMove45), (EN.Certificate.SharedKeys.v31448, maskMove46), (EN.Certificate.SharedKeys.v31448, maskMove47), (EN.Certificate.SharedKeys.v31503, maskMove48), (EN.Certificate.SharedKeys.v31400, maskMove25), (EN.Certificate.SharedKeys.v31455, maskMove26), (EN.Certificate.SharedKeys.v31455, maskMove27), (EN.Certificate.SharedKeys.v31509, maskMove28), (EN.Certificate.SharedKeys.v31533, maskMove29), (EN.Certificate.SharedKeys.v31577, maskMove30), (EN.Certificate.SharedKeys.v31577, maskMove31), (EN.Certificate.SharedKeys.v31619, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex4 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨758, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-1397283) 67108864, #[(⟨6, 758, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39532, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48563, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48567, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48567, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48575, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05842, maskMove0), (EN.Certificate.SharedKeys.v21908, maskMove33), (EN.Certificate.SharedKeys.v22332, maskMove34), (EN.Certificate.SharedKeys.v24272, maskMove35), (EN.Certificate.SharedKeys.v24337, maskMove36), (EN.Certificate.SharedKeys.v25985, maskMove37), (EN.Certificate.SharedKeys.v26165, maskMove38), (EN.Certificate.SharedKeys.v26722, maskMove39), (EN.Certificate.SharedKeys.v26854, maskMove40), (EN.Certificate.SharedKeys.v25997, maskMove9), (EN.Certificate.SharedKeys.v26184, maskMove10), (EN.Certificate.SharedKeys.v26732, maskMove11), (EN.Certificate.SharedKeys.v26864, maskMove12), (EN.Certificate.SharedKeys.v30305, maskMove13), (EN.Certificate.SharedKeys.v30338, maskMove14), (EN.Certificate.SharedKeys.v30752, maskMove15), (EN.Certificate.SharedKeys.v30792, maskMove16), (EN.Certificate.SharedKeys.v31302, maskMove41), (EN.Certificate.SharedKeys.v31334, maskMove42), (EN.Certificate.SharedKeys.v31334, maskMove43), (EN.Certificate.SharedKeys.v31368, maskMove44), (EN.Certificate.SharedKeys.v31394, maskMove45), (EN.Certificate.SharedKeys.v31448, maskMove46), (EN.Certificate.SharedKeys.v31448, maskMove47), (EN.Certificate.SharedKeys.v31503, maskMove48), (EN.Certificate.SharedKeys.v31400, maskMove25), (EN.Certificate.SharedKeys.v31455, maskMove26), (EN.Certificate.SharedKeys.v31455, maskMove27), (EN.Certificate.SharedKeys.v31509, maskMove28), (EN.Certificate.SharedKeys.v31533, maskMove29), (EN.Certificate.SharedKeys.v31577, maskMove30), (EN.Certificate.SharedKeys.v31577, maskMove31), (EN.Certificate.SharedKeys.v31619, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex4 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (1, 3), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-57091) 4194304, #[(⟨4, 31, 1, 4, #[0, 0, 1, 1]⟩, 1), (⟨4, 31, 1, 4, #[0, 0, 1, 2]⟩, -1), (⟨5, 187, 0, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 7, #[0, 1, 1, 0, 0]⟩, -2), (⟨5, 223, 2, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 6, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 511, 2, 6, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00663, maskMove49), (EN.Certificate.SharedKeys.v02145, maskMove50), (EN.Certificate.SharedKeys.v02915, maskMove51), (EN.Certificate.SharedKeys.v02970, maskMove52), (EN.Certificate.SharedKeys.v03429, maskMove53), (EN.Certificate.SharedKeys.v03175, maskMove54), (EN.Certificate.SharedKeys.v03595, maskMove55), (EN.Certificate.SharedKeys.v03595, maskMove56), (EN.Certificate.SharedKeys.v03749, maskMove57)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (1, 3), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-57091) 4194304, #[(⟨4, 31, 1, 4, #[0, 0, 1, 1]⟩, 1), (⟨4, 31, 1, 4, #[0, 0, 1, 2]⟩, -1), (⟨5, 187, 0, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 7, #[0, 1, 1, 0, 0]⟩, -2), (⟨5, 223, 0, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 255, 1, 6, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 511, 2, 6, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00663, maskMove49), (EN.Certificate.SharedKeys.v02145, maskMove50), (EN.Certificate.SharedKeys.v02915, maskMove51), (EN.Certificate.SharedKeys.v02970, maskMove52), (EN.Certificate.SharedKeys.v03429, maskMove53), (EN.Certificate.SharedKeys.v03175, maskMove54), (EN.Certificate.SharedKeys.v03595, maskMove55), (EN.Certificate.SharedKeys.v03595, maskMove56), (EN.Certificate.SharedKeys.v03749, maskMove57)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (1, 3), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-988451) 67108864, #[(⟨4, 31, 1, 4, #[0, 0, 1, 1]⟩, 1), (⟨4, 31, 1, 4, #[0, 1, 1, 1]⟩, -1), (⟨5, 63, 1, 5, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 223, 0, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 223, 2, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 7, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 127, 1, 5, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 255, 1, 6, #[0, 0, 1, 0, 1]⟩, -2), (⟨5, 511, 2, 6, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00668, maskMove49), (EN.Certificate.SharedKeys.v01607, maskMove58), (EN.Certificate.SharedKeys.v01825, maskMove59), (EN.Certificate.SharedKeys.v02915, maskMove51), (EN.Certificate.SharedKeys.v03429, maskMove53), (EN.Certificate.SharedKeys.v02970, maskMove60), (EN.Certificate.SharedKeys.v03429, maskMove61), (EN.Certificate.SharedKeys.v03595, maskMove55), (EN.Certificate.SharedKeys.v03749, maskMove57)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (1, 3), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-988451) 67108864, #[(⟨4, 31, 1, 4, #[0, 0, 1, 1]⟩, 1), (⟨4, 31, 1, 4, #[0, 1, 1, 1]⟩, -1), (⟨5, 63, 1, 5, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 223, 2, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 223, 0, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨5, 495, 0, 7, #[0, 1, 1, 0, 0]⟩, -1), (⟨5, 127, 1, 5, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 255, 1, 6, #[0, 0, 1, 0, 1]⟩, -2), (⟨5, 511, 2, 6, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00668, maskMove49), (EN.Certificate.SharedKeys.v01607, maskMove58), (EN.Certificate.SharedKeys.v01825, maskMove59), (EN.Certificate.SharedKeys.v02915, maskMove51), (EN.Certificate.SharedKeys.v03429, maskMove53), (EN.Certificate.SharedKeys.v02970, maskMove60), (EN.Certificate.SharedKeys.v03429, maskMove61), (EN.Certificate.SharedKeys.v03595, maskMove55), (EN.Certificate.SharedKeys.v03749, maskMove57)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-5610813) 67108864, #[(⟨5, 187, 0, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 0, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 758, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 1, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 5, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02133, maskMove62), (EN.Certificate.SharedKeys.v05849, maskMove63), (EN.Certificate.SharedKeys.v06694, maskMove64), (EN.Certificate.SharedKeys.v08702, maskMove65), (EN.Certificate.SharedKeys.v09214, maskMove66), (EN.Certificate.SharedKeys.v08730, maskMove67), (EN.Certificate.SharedKeys.v09241, maskMove68), (EN.Certificate.SharedKeys.v12052, maskMove69), (EN.Certificate.SharedKeys.v12176, maskMove70), (EN.Certificate.SharedKeys.v12788, maskMove71), (EN.Certificate.SharedKeys.v12919, maskMove72), (EN.Certificate.SharedKeys.v13515, maskMove73), (EN.Certificate.SharedKeys.v13718, maskMove74), (EN.Certificate.SharedKeys.v13548, maskMove75), (EN.Certificate.SharedKeys.v13751, maskMove76), (EN.Certificate.SharedKeys.v14001, maskMove77), (EN.Certificate.SharedKeys.v14277, maskMove78)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (203101) 8388608, #[(⟨5, 187, 0, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 0, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 635, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 766, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5911, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 1, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 5, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02145, maskMove62), (EN.Certificate.SharedKeys.v04592, maskMove79), (EN.Certificate.SharedKeys.v06455, maskMove80), (EN.Certificate.SharedKeys.v06490, maskMove81), (EN.Certificate.SharedKeys.v08965, maskMove82), (EN.Certificate.SharedKeys.v06694, maskMove64), (EN.Certificate.SharedKeys.v09214, maskMove66), (EN.Certificate.SharedKeys.v09241, maskMove68), (EN.Certificate.SharedKeys.v12176, maskMove70), (EN.Certificate.SharedKeys.v12403, maskMove83), (EN.Certificate.SharedKeys.v12665, maskMove84), (EN.Certificate.SharedKeys.v12698, maskMove85), (EN.Certificate.SharedKeys.v13437, maskMove86), (EN.Certificate.SharedKeys.v12919, maskMove72), (EN.Certificate.SharedKeys.v13718, maskMove74), (EN.Certificate.SharedKeys.v13751, maskMove76), (EN.Certificate.SharedKeys.v14277, maskMove78)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-295899) 16777216, #[(⟨5, 187, 0, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 0, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 695, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 5, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6007, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 5, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02136, maskMove62), (EN.Certificate.SharedKeys.v05321, maskMove87), (EN.Certificate.SharedKeys.v06490, maskMove81), (EN.Certificate.SharedKeys.v07517, maskMove88), (EN.Certificate.SharedKeys.v08965, maskMove82), (EN.Certificate.SharedKeys.v08730, maskMove67), (EN.Certificate.SharedKeys.v09241, maskMove68), (EN.Certificate.SharedKeys.v12052, maskMove69), (EN.Certificate.SharedKeys.v12176, maskMove70), (EN.Certificate.SharedKeys.v09954, maskMove89), (EN.Certificate.SharedKeys.v12698, maskMove85), (EN.Certificate.SharedKeys.v11027, maskMove90), (EN.Certificate.SharedKeys.v13437, maskMove86), (EN.Certificate.SharedKeys.v13548, maskMove75), (EN.Certificate.SharedKeys.v13751, maskMove76), (EN.Certificate.SharedKeys.v14001, maskMove77), (EN.Certificate.SharedKeys.v14277, maskMove78)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-56623) 67108864, #[(⟨5, 187, 0, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 0, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 695, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 1, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 1, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 5, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6007, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 5, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02140, maskMove62), (EN.Certificate.SharedKeys.v05258, maskMove91), (EN.Certificate.SharedKeys.v06455, maskMove80), (EN.Certificate.SharedKeys.v07517, maskMove88), (EN.Certificate.SharedKeys.v08965, maskMove82), (EN.Certificate.SharedKeys.v08702, maskMove65), (EN.Certificate.SharedKeys.v09214, maskMove66), (EN.Certificate.SharedKeys.v12052, maskMove69), (EN.Certificate.SharedKeys.v12176, maskMove70), (EN.Certificate.SharedKeys.v09884, maskMove92), (EN.Certificate.SharedKeys.v12665, maskMove84), (EN.Certificate.SharedKeys.v11027, maskMove90), (EN.Certificate.SharedKeys.v13437, maskMove86), (EN.Certificate.SharedKeys.v13515, maskMove73), (EN.Certificate.SharedKeys.v13718, maskMove74), (EN.Certificate.SharedKeys.v14001, maskMove77), (EN.Certificate.SharedKeys.v14277, maskMove78)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-2754955) 33554432, #[(⟨5, 187, 0, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 0, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1780, 6, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 2, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 2, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 1, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 1, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 5, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6007, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 5, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02132, maskMove62), (EN.Certificate.SharedKeys.v08638, maskMove93), (EN.Certificate.SharedKeys.v12403, maskMove83), (EN.Certificate.SharedKeys.v09884, maskMove92), (EN.Certificate.SharedKeys.v12665, maskMove84), (EN.Certificate.SharedKeys.v09954, maskMove89), (EN.Certificate.SharedKeys.v12698, maskMove85), (EN.Certificate.SharedKeys.v11027, maskMove90), (EN.Certificate.SharedKeys.v13437, maskMove86), (EN.Certificate.SharedKeys.v12788, maskMove71), (EN.Certificate.SharedKeys.v12919, maskMove72), (EN.Certificate.SharedKeys.v13515, maskMove73), (EN.Certificate.SharedKeys.v13718, maskMove74), (EN.Certificate.SharedKeys.v13548, maskMove75), (EN.Certificate.SharedKeys.v13751, maskMove76), (EN.Certificate.SharedKeys.v14001, maskMove77), (EN.Certificate.SharedKeys.v14277, maskMove78)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨758, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-3917605) 67108864, #[(⟨6, 758, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6894, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39918, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43894, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43894, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48045, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 41964, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48565, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05849, maskMove94), (EN.Certificate.SharedKeys.v16470, maskMove95), (EN.Certificate.SharedKeys.v17241, maskMove96), (EN.Certificate.SharedKeys.v18517, maskMove97), (EN.Certificate.SharedKeys.v19339, maskMove98), (EN.Certificate.SharedKeys.v18524, maskMove2), (EN.Certificate.SharedKeys.v19339, maskMove99), (EN.Certificate.SharedKeys.v22583, maskMove6), (EN.Certificate.SharedKeys.v23173, maskMove8), (EN.Certificate.SharedKeys.v22333, maskMove34), (EN.Certificate.SharedKeys.v24338, maskMove36), (EN.Certificate.SharedKeys.v26167, maskMove38), (EN.Certificate.SharedKeys.v26855, maskMove40), (EN.Certificate.SharedKeys.v26182, maskMove10), (EN.Certificate.SharedKeys.v26863, maskMove12), (EN.Certificate.SharedKeys.v30339, maskMove14), (EN.Certificate.SharedKeys.v30793, maskMove16), (EN.Certificate.SharedKeys.v24273, maskMove100), (EN.Certificate.SharedKeys.v24338, maskMove101), (EN.Certificate.SharedKeys.v26731, maskMove102), (EN.Certificate.SharedKeys.v26863, maskMove103), (EN.Certificate.SharedKeys.v26723, maskMove18), (EN.Certificate.SharedKeys.v26855, maskMove20), (EN.Certificate.SharedKeys.v30753, maskMove104), (EN.Certificate.SharedKeys.v30793, maskMove105), (EN.Certificate.SharedKeys.v31335, maskMove42), (EN.Certificate.SharedKeys.v31369, maskMove44), (EN.Certificate.SharedKeys.v31449, maskMove46), (EN.Certificate.SharedKeys.v31504, maskMove48), (EN.Certificate.SharedKeys.v31454, maskMove26), (EN.Certificate.SharedKeys.v31504, maskMove106), (EN.Certificate.SharedKeys.v31578, maskMove30), (EN.Certificate.SharedKeys.v31620, maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨758, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-3917605) 67108864, #[(⟨6, 758, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6894, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39918, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44012, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44012, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48108, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39548, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48565, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05849, maskMove94), (EN.Certificate.SharedKeys.v16470, maskMove95), (EN.Certificate.SharedKeys.v17241, maskMove96), (EN.Certificate.SharedKeys.v18517, maskMove97), (EN.Certificate.SharedKeys.v19339, maskMove98), (EN.Certificate.SharedKeys.v18524, maskMove2), (EN.Certificate.SharedKeys.v19339, maskMove99), (EN.Certificate.SharedKeys.v22583, maskMove6), (EN.Certificate.SharedKeys.v23173, maskMove8), (EN.Certificate.SharedKeys.v22333, maskMove34), (EN.Certificate.SharedKeys.v24338, maskMove36), (EN.Certificate.SharedKeys.v26167, maskMove38), (EN.Certificate.SharedKeys.v26855, maskMove40), (EN.Certificate.SharedKeys.v26182, maskMove10), (EN.Certificate.SharedKeys.v26863, maskMove12), (EN.Certificate.SharedKeys.v30339, maskMove14), (EN.Certificate.SharedKeys.v30793, maskMove16), (EN.Certificate.SharedKeys.v24273, maskMove100), (EN.Certificate.SharedKeys.v24338, maskMove101), (EN.Certificate.SharedKeys.v26731, maskMove102), (EN.Certificate.SharedKeys.v26863, maskMove103), (EN.Certificate.SharedKeys.v26723, maskMove18), (EN.Certificate.SharedKeys.v26855, maskMove20), (EN.Certificate.SharedKeys.v30753, maskMove104), (EN.Certificate.SharedKeys.v30793, maskMove105), (EN.Certificate.SharedKeys.v31335, maskMove42), (EN.Certificate.SharedKeys.v31369, maskMove44), (EN.Certificate.SharedKeys.v31449, maskMove46), (EN.Certificate.SharedKeys.v31504, maskMove48), (EN.Certificate.SharedKeys.v31454, maskMove26), (EN.Certificate.SharedKeys.v31504, maskMove106), (EN.Certificate.SharedKeys.v31578, maskMove30), (EN.Certificate.SharedKeys.v31620, maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨758, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (380215) 67108864, #[(⟨6, 758, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6823, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39654, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39918, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48045, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48108, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48109, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43889, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48575, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05848, maskMove94), (EN.Certificate.SharedKeys.v17948, maskMove107), (EN.Certificate.SharedKeys.v18517, maskMove97), (EN.Certificate.SharedKeys.v18524, maskMove108), (EN.Certificate.SharedKeys.v19339, maskMove98), (EN.Certificate.SharedKeys.v22487, maskMove5), (EN.Certificate.SharedKeys.v22583, maskMove6), (EN.Certificate.SharedKeys.v22583, maskMove109), (EN.Certificate.SharedKeys.v23173, maskMove8), (EN.Certificate.SharedKeys.v25989, maskMove37), (EN.Certificate.SharedKeys.v26167, maskMove38), (EN.Certificate.SharedKeys.v26723, maskMove39), (EN.Certificate.SharedKeys.v26855, maskMove40), (EN.Certificate.SharedKeys.v30306, maskMove13), (EN.Certificate.SharedKeys.v30339, maskMove14), (EN.Certificate.SharedKeys.v30753, maskMove15), (EN.Certificate.SharedKeys.v30793, maskMove16), (EN.Certificate.SharedKeys.v25993, maskMove110), (EN.Certificate.SharedKeys.v26731, maskMove102), (EN.Certificate.SharedKeys.v26182, maskMove111), (EN.Certificate.SharedKeys.v26863, maskMove103), (EN.Certificate.SharedKeys.v30306, maskMove112), (EN.Certificate.SharedKeys.v30753, maskMove104), (EN.Certificate.SharedKeys.v30339, maskMove113), (EN.Certificate.SharedKeys.v30793, maskMove105), (EN.Certificate.SharedKeys.v31395, maskMove45), (EN.Certificate.SharedKeys.v31449, maskMove46), (EN.Certificate.SharedKeys.v31454, maskMove47), (EN.Certificate.SharedKeys.v31504, maskMove48), (EN.Certificate.SharedKeys.v31534, maskMove29), (EN.Certificate.SharedKeys.v31578, maskMove30), (EN.Certificate.SharedKeys.v31578, maskMove114), (EN.Certificate.SharedKeys.v31620, maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨758, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (380215) 67108864, #[(⟨6, 758, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6823, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39654, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39918, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48045, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48108, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48109, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43889, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48575, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05848, maskMove94), (EN.Certificate.SharedKeys.v17948, maskMove107), (EN.Certificate.SharedKeys.v18517, maskMove97), (EN.Certificate.SharedKeys.v18524, maskMove108), (EN.Certificate.SharedKeys.v19339, maskMove98), (EN.Certificate.SharedKeys.v22487, maskMove5), (EN.Certificate.SharedKeys.v22583, maskMove6), (EN.Certificate.SharedKeys.v22583, maskMove109), (EN.Certificate.SharedKeys.v23173, maskMove8), (EN.Certificate.SharedKeys.v25989, maskMove37), (EN.Certificate.SharedKeys.v26167, maskMove38), (EN.Certificate.SharedKeys.v26723, maskMove39), (EN.Certificate.SharedKeys.v26855, maskMove40), (EN.Certificate.SharedKeys.v30306, maskMove13), (EN.Certificate.SharedKeys.v30339, maskMove14), (EN.Certificate.SharedKeys.v30753, maskMove15), (EN.Certificate.SharedKeys.v30793, maskMove16), (EN.Certificate.SharedKeys.v25993, maskMove110), (EN.Certificate.SharedKeys.v26731, maskMove102), (EN.Certificate.SharedKeys.v26182, maskMove111), (EN.Certificate.SharedKeys.v26863, maskMove103), (EN.Certificate.SharedKeys.v30306, maskMove112), (EN.Certificate.SharedKeys.v30753, maskMove104), (EN.Certificate.SharedKeys.v30339, maskMove113), (EN.Certificate.SharedKeys.v30793, maskMove105), (EN.Certificate.SharedKeys.v31395, maskMove45), (EN.Certificate.SharedKeys.v31449, maskMove46), (EN.Certificate.SharedKeys.v31454, maskMove47), (EN.Certificate.SharedKeys.v31504, maskMove48), (EN.Certificate.SharedKeys.v31534, maskMove29), (EN.Certificate.SharedKeys.v31578, maskMove30), (EN.Certificate.SharedKeys.v31578, maskMove114), (EN.Certificate.SharedKeys.v31620, maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06336
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06352

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 4
  source := 758
  destination := 758
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 5
  source := 526806
  destination := 39532
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 526838
  destination := 39548
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 527830
  destination := 41964
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 527862
  destination := 41966
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 543190
  destination := 43889
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 543222
  destination := 43894
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 544214
  destination := 44012
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 544246
  destination := 44014
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 657878
  destination := 43889
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 657910
  destination := 43894
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 658902
  destination := 44012
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 658934
  destination := 44014
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 674262
  destination := 48044
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 674294
  destination := 48045
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 675286
  destination := 48108
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 675318
  destination := 48109
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1575382
  destination := 48560
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1575414
  destination := 48561
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1576406
  destination := 48561
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1576438
  destination := 48563
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1591766
  destination := 48564
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1591798
  destination := 48565
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1592790
  destination := 48565
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1592822
  destination := 48567
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1706454
  destination := 48564
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1706486
  destination := 48565
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1707478
  destination := 48565
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1707510
  destination := 48567
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1722838
  destination := 48572
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1722870
  destination := 48573
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1723862
  destination := 48573
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1723894
  destination := 48575
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 3
  source := 187
  destination := 187
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 4
  source := 8811
  destination := 758
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 4
  source := 8827
  destination := 766
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 4
  source := 9067
  destination := 1781
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 4
  source := 9083
  destination := 1789
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 4
  source := 10859
  destination := 1781
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 4
  source := 10875
  destination := 1789
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 4
  source := 11115
  destination := 5875
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 4
  source := 11131
  destination := 5879
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 4
  source := 25195
  destination := 5948
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 4
  source := 25211
  destination := 5949
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 4
  source := 25451
  destination := 6010
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 4
  source := 25467
  destination := 6011
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 4
  source := 27243
  destination := 6010
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 4
  source := 27259
  destination := 6011
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 4
  source := 27499
  destination := 6014
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 4
  source := 27515
  destination := 6015
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 4
  source := 635
  destination := 635
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 4
  source := 891
  destination := 763
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 4
  source := 2683
  destination := 763
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 4
  source := 2939
  destination := 1783
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 4
  source := 17019
  destination := 5911
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 17275
  destination := 5943
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 4
  source := 19067
  destination := 5943
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 4
  source := 19323
  destination := 6007
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 875
  destination := 695
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 2923
  destination := 955
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 17259
  destination := 1885
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 19307
  destination := 2013
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 2667
  destination := 695
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 19051
  destination := 1885
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 17003
  destination := 1780
  witness := ⟨#[3, 1, 2, 4, 0, 5], #[4, 1, 2, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 758
  destination := 758
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 2550
  destination := 2550
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 3574
  destination := 3054
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 18934
  destination := 6894
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 19958
  destination := 7150
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 133622
  destination := 6894
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 134646
  destination := 7150
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 150006
  destination := 39662
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 151030
  destination := 39918
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1051126
  destination := 41964
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1052150
  destination := 41966
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1067510
  destination := 44012
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1068534
  destination := 44014
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1182198
  destination := 44012
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1183222
  destination := 44014
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1198582
  destination := 48108
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 1199606
  destination := 48109
  witness := ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 1707510
  destination := 48567
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 3542
  destination := 2550
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 19926
  destination := 6894
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 134614
  destination := 6894
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 150998
  destination := 39662
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1052118
  destination := 39548
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1068502
  destination := 43894
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 1183190
  destination := 43894
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 1199574
  destination := 48045
  witness := ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 1576406
  destination := 48561
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 1723862
  destination := 48573
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 18902
  destination := 6823
  witness := ⟨#[1, 2, 0, 3, 4, 5, 6], #[2, 0, 1, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 149974
  destination := 39654
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 1067478
  destination := 43889
  witness := ⟨#[2, 0, 1, 5, 6, 3, 4], #[1, 2, 0, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 1198550
  destination := 48044
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 133590
  destination := 6823
  witness := ⟨#[1, 2, 3, 0, 4, 5, 6], #[3, 0, 1, 2, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 1182166
  destination := 43889
  witness := ⟨#[2, 0, 5, 1, 6, 3, 4], #[1, 3, 0, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 1706454
  destination := 48564
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 1051094
  destination := 39532
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 3
  source := 311
  destination := 187
  witness := ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 3
  source := 319
  destination := 223
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 3
  source := 375
  destination := 223
  witness := ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 3
  source := 383
  destination := 255
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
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
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 3
  source := 887
  destination := 495
  witness := ⟨#[1, 0, 3, 4, 2], #[1, 0, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 3
  source := 895
  destination := 511
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 3
  source := 567
  destination := 187
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 3
  source := 575
  destination := 223
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 3
  source := 631
  destination := 223
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 3
  source := 639
  destination := 255
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 3
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove115 : CheckedMaskMove where
  level := 3
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨758, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-4480571) 67108864, #[(⟨6, 758, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39532, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48563, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48565, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48565, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48567, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48572, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48575, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05847, maskMove0), (EN.Certificate.SharedKeys.v21909, maskMove1), (EN.Certificate.SharedKeys.v22333, maskMove2), (EN.Certificate.SharedKeys.v24273, maskMove3), (EN.Certificate.SharedKeys.v24338, maskMove4), (EN.Certificate.SharedKeys.v25989, maskMove5), (EN.Certificate.SharedKeys.v26167, maskMove6), (EN.Certificate.SharedKeys.v26723, maskMove7), (EN.Certificate.SharedKeys.v26855, maskMove8), (EN.Certificate.SharedKeys.v25993, maskMove9), (EN.Certificate.SharedKeys.v26182, maskMove10), (EN.Certificate.SharedKeys.v26731, maskMove11), (EN.Certificate.SharedKeys.v26863, maskMove12), (EN.Certificate.SharedKeys.v30306, maskMove13), (EN.Certificate.SharedKeys.v30339, maskMove14), (EN.Certificate.SharedKeys.v30753, maskMove15), (EN.Certificate.SharedKeys.v30793, maskMove16), (EN.Certificate.SharedKeys.v31303, maskMove17), (EN.Certificate.SharedKeys.v31335, maskMove18), (EN.Certificate.SharedKeys.v31335, maskMove19), (EN.Certificate.SharedKeys.v31369, maskMove20), (EN.Certificate.SharedKeys.v31395, maskMove21), (EN.Certificate.SharedKeys.v31449, maskMove22), (EN.Certificate.SharedKeys.v31454, maskMove23), (EN.Certificate.SharedKeys.v31504, maskMove24), (EN.Certificate.SharedKeys.v31395, maskMove25), (EN.Certificate.SharedKeys.v31454, maskMove26), (EN.Certificate.SharedKeys.v31449, maskMove27), (EN.Certificate.SharedKeys.v31504, maskMove28), (EN.Certificate.SharedKeys.v31534, maskMove29), (EN.Certificate.SharedKeys.v31578, maskMove30), (EN.Certificate.SharedKeys.v31578, maskMove31), (EN.Certificate.SharedKeys.v31620, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex4 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨758, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-4480571) 67108864, #[(⟨6, 758, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39532, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48563, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48565, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48565, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48567, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48572, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48575, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05847, maskMove0), (EN.Certificate.SharedKeys.v21909, maskMove1), (EN.Certificate.SharedKeys.v22333, maskMove2), (EN.Certificate.SharedKeys.v24273, maskMove3), (EN.Certificate.SharedKeys.v24338, maskMove4), (EN.Certificate.SharedKeys.v25989, maskMove5), (EN.Certificate.SharedKeys.v26167, maskMove6), (EN.Certificate.SharedKeys.v26723, maskMove7), (EN.Certificate.SharedKeys.v26855, maskMove8), (EN.Certificate.SharedKeys.v25993, maskMove9), (EN.Certificate.SharedKeys.v26182, maskMove10), (EN.Certificate.SharedKeys.v26731, maskMove11), (EN.Certificate.SharedKeys.v26863, maskMove12), (EN.Certificate.SharedKeys.v30306, maskMove13), (EN.Certificate.SharedKeys.v30339, maskMove14), (EN.Certificate.SharedKeys.v30753, maskMove15), (EN.Certificate.SharedKeys.v30793, maskMove16), (EN.Certificate.SharedKeys.v31303, maskMove17), (EN.Certificate.SharedKeys.v31335, maskMove18), (EN.Certificate.SharedKeys.v31335, maskMove19), (EN.Certificate.SharedKeys.v31369, maskMove20), (EN.Certificate.SharedKeys.v31395, maskMove21), (EN.Certificate.SharedKeys.v31449, maskMove22), (EN.Certificate.SharedKeys.v31454, maskMove23), (EN.Certificate.SharedKeys.v31504, maskMove24), (EN.Certificate.SharedKeys.v31395, maskMove25), (EN.Certificate.SharedKeys.v31454, maskMove26), (EN.Certificate.SharedKeys.v31449, maskMove27), (EN.Certificate.SharedKeys.v31504, maskMove28), (EN.Certificate.SharedKeys.v31534, maskMove29), (EN.Certificate.SharedKeys.v31578, maskMove30), (EN.Certificate.SharedKeys.v31578, maskMove31), (EN.Certificate.SharedKeys.v31620, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex4 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 4), (1, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-2627543) 33554432, #[(⟨5, 187, 3, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 3, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 758, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5875, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 4, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 4, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 8, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 8, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02186, maskMove33), (EN.Certificate.SharedKeys.v05856, maskMove34), (EN.Certificate.SharedKeys.v06752, maskMove35), (EN.Certificate.SharedKeys.v08772, maskMove36), (EN.Certificate.SharedKeys.v09281, maskMove37), (EN.Certificate.SharedKeys.v08793, maskMove38), (EN.Certificate.SharedKeys.v09295, maskMove39), (EN.Certificate.SharedKeys.v12075, maskMove40), (EN.Certificate.SharedKeys.v12194, maskMove41), (EN.Certificate.SharedKeys.v12772, maskMove42), (EN.Certificate.SharedKeys.v12951, maskMove43), (EN.Certificate.SharedKeys.v13581, maskMove44), (EN.Certificate.SharedKeys.v13784, maskMove45), (EN.Certificate.SharedKeys.v13595, maskMove46), (EN.Certificate.SharedKeys.v13798, maskMove47), (EN.Certificate.SharedKeys.v14020, maskMove48), (EN.Certificate.SharedKeys.v14296, maskMove49)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 4), (1, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-601379) 67108864, #[(⟨5, 187, 3, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 3, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 635, 3, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 766, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5911, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 4, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 8, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02198, maskMove33), (EN.Certificate.SharedKeys.v04616, maskMove50), (EN.Certificate.SharedKeys.v06567, maskMove51), (EN.Certificate.SharedKeys.v06581, maskMove52), (EN.Certificate.SharedKeys.v09023, maskMove53), (EN.Certificate.SharedKeys.v06752, maskMove35), (EN.Certificate.SharedKeys.v09281, maskMove37), (EN.Certificate.SharedKeys.v09295, maskMove39), (EN.Certificate.SharedKeys.v12194, maskMove41), (EN.Certificate.SharedKeys.v12367, maskMove54), (EN.Certificate.SharedKeys.v12725, maskMove55), (EN.Certificate.SharedKeys.v12730, maskMove56), (EN.Certificate.SharedKeys.v13455, maskMove57), (EN.Certificate.SharedKeys.v12951, maskMove43), (EN.Certificate.SharedKeys.v13784, maskMove45), (EN.Certificate.SharedKeys.v13798, maskMove47), (EN.Certificate.SharedKeys.v14296, maskMove49)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 4), (1, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-3950971) 33554432, #[(⟨5, 187, 3, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 3, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 695, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 8, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6007, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 8, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02193, maskMove33), (EN.Certificate.SharedKeys.v05328, maskMove58), (EN.Certificate.SharedKeys.v06567, maskMove51), (EN.Certificate.SharedKeys.v07554, maskMove59), (EN.Certificate.SharedKeys.v09023, maskMove53), (EN.Certificate.SharedKeys.v08772, maskMove36), (EN.Certificate.SharedKeys.v09281, maskMove37), (EN.Certificate.SharedKeys.v12075, maskMove40), (EN.Certificate.SharedKeys.v12194, maskMove41), (EN.Certificate.SharedKeys.v09968, maskMove60), (EN.Certificate.SharedKeys.v12725, maskMove55), (EN.Certificate.SharedKeys.v11059, maskMove61), (EN.Certificate.SharedKeys.v13455, maskMove57), (EN.Certificate.SharedKeys.v13581, maskMove44), (EN.Certificate.SharedKeys.v13784, maskMove45), (EN.Certificate.SharedKeys.v14020, maskMove48), (EN.Certificate.SharedKeys.v14296, maskMove49)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 4), (1, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-361501) 67108864, #[(⟨5, 187, 3, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 3, 5, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 695, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 8, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 4, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 4, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 8, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6007, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 8, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02189, maskMove33), (EN.Certificate.SharedKeys.v05398, maskMove62), (EN.Certificate.SharedKeys.v06581, maskMove52), (EN.Certificate.SharedKeys.v07554, maskMove59), (EN.Certificate.SharedKeys.v09023, maskMove53), (EN.Certificate.SharedKeys.v08793, maskMove38), (EN.Certificate.SharedKeys.v09295, maskMove39), (EN.Certificate.SharedKeys.v12075, maskMove40), (EN.Certificate.SharedKeys.v12194, maskMove41), (EN.Certificate.SharedKeys.v10017, maskMove63), (EN.Certificate.SharedKeys.v12730, maskMove56), (EN.Certificate.SharedKeys.v11059, maskMove61), (EN.Certificate.SharedKeys.v13455, maskMove57), (EN.Certificate.SharedKeys.v13595, maskMove46), (EN.Certificate.SharedKeys.v13798, maskMove47), (EN.Certificate.SharedKeys.v14020, maskMove48), (EN.Certificate.SharedKeys.v14296, maskMove49)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 4), (1, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-134303) 2097152, #[(⟨5, 187, 3, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 3, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1780, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 4, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 8, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 4, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 4, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 8, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6007, 4, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 8, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02185, maskMove33), (EN.Certificate.SharedKeys.v08565, maskMove64), (EN.Certificate.SharedKeys.v12367, maskMove54), (EN.Certificate.SharedKeys.v09968, maskMove60), (EN.Certificate.SharedKeys.v12725, maskMove55), (EN.Certificate.SharedKeys.v10017, maskMove63), (EN.Certificate.SharedKeys.v12730, maskMove56), (EN.Certificate.SharedKeys.v11059, maskMove61), (EN.Certificate.SharedKeys.v13455, maskMove57), (EN.Certificate.SharedKeys.v12772, maskMove42), (EN.Certificate.SharedKeys.v12951, maskMove43), (EN.Certificate.SharedKeys.v13581, maskMove44), (EN.Certificate.SharedKeys.v13784, maskMove45), (EN.Certificate.SharedKeys.v13595, maskMove46), (EN.Certificate.SharedKeys.v13798, maskMove47), (EN.Certificate.SharedKeys.v14020, maskMove48), (EN.Certificate.SharedKeys.v14296, maskMove49)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨758, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (463999) 67108864, #[(⟨6, 758, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39918, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05856, maskMove65), (EN.Certificate.SharedKeys.v16471, maskMove66), (EN.Certificate.SharedKeys.v17243, maskMove67), (EN.Certificate.SharedKeys.v18518, maskMove68), (EN.Certificate.SharedKeys.v19340, maskMove69), (EN.Certificate.SharedKeys.v18526, maskMove70), (EN.Certificate.SharedKeys.v19347, maskMove71), (EN.Certificate.SharedKeys.v22584, maskMove72), (EN.Certificate.SharedKeys.v23174, maskMove73), (EN.Certificate.SharedKeys.v22330, maskMove2), (EN.Certificate.SharedKeys.v24339, maskMove4), (EN.Certificate.SharedKeys.v26166, maskMove6), (EN.Certificate.SharedKeys.v26856, maskMove8), (EN.Certificate.SharedKeys.v26183, maskMove10), (EN.Certificate.SharedKeys.v26865, maskMove12), (EN.Certificate.SharedKeys.v30340, maskMove14), (EN.Certificate.SharedKeys.v30794, maskMove16), (EN.Certificate.SharedKeys.v24278, maskMove74), (EN.Certificate.SharedKeys.v24344, maskMove75), (EN.Certificate.SharedKeys.v26739, maskMove76), (EN.Certificate.SharedKeys.v26871, maskMove77), (EN.Certificate.SharedKeys.v26740, maskMove78), (EN.Certificate.SharedKeys.v26872, maskMove79), (EN.Certificate.SharedKeys.v30758, maskMove80), (EN.Certificate.SharedKeys.v30800, maskMove81), (EN.Certificate.SharedKeys.v31336, maskMove18), (EN.Certificate.SharedKeys.v31370, maskMove20), (EN.Certificate.SharedKeys.v31450, maskMove22), (EN.Certificate.SharedKeys.v31505, maskMove24), (EN.Certificate.SharedKeys.v31456, maskMove26), (EN.Certificate.SharedKeys.v31510, maskMove82), (EN.Certificate.SharedKeys.v31579, maskMove30), (EN.Certificate.SharedKeys.v31621, maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨758, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-508671) 8388608, #[(⟨6, 758, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39918, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05855, maskMove65), (EN.Certificate.SharedKeys.v16475, maskMove83), (EN.Certificate.SharedKeys.v17243, maskMove67), (EN.Certificate.SharedKeys.v18537, maskMove84), (EN.Certificate.SharedKeys.v19340, maskMove69), (EN.Certificate.SharedKeys.v18538, maskMove85), (EN.Certificate.SharedKeys.v19347, maskMove71), (EN.Certificate.SharedKeys.v22595, maskMove86), (EN.Certificate.SharedKeys.v23174, maskMove73), (EN.Certificate.SharedKeys.v24271, maskMove3), (EN.Certificate.SharedKeys.v24339, maskMove4), (EN.Certificate.SharedKeys.v26724, maskMove7), (EN.Certificate.SharedKeys.v26856, maskMove8), (EN.Certificate.SharedKeys.v26733, maskMove11), (EN.Certificate.SharedKeys.v26865, maskMove12), (EN.Certificate.SharedKeys.v30754, maskMove15), (EN.Certificate.SharedKeys.v30794, maskMove16), (EN.Certificate.SharedKeys.v22344, maskMove87), (EN.Certificate.SharedKeys.v24344, maskMove75), (EN.Certificate.SharedKeys.v26189, maskMove88), (EN.Certificate.SharedKeys.v26871, maskMove77), (EN.Certificate.SharedKeys.v26191, maskMove89), (EN.Certificate.SharedKeys.v26872, maskMove79), (EN.Certificate.SharedKeys.v30345, maskMove90), (EN.Certificate.SharedKeys.v30800, maskMove81), (EN.Certificate.SharedKeys.v31339, maskMove91), (EN.Certificate.SharedKeys.v31370, maskMove20), (EN.Certificate.SharedKeys.v31459, maskMove23), (EN.Certificate.SharedKeys.v31505, maskMove24), (EN.Certificate.SharedKeys.v31460, maskMove27), (EN.Certificate.SharedKeys.v31510, maskMove82), (EN.Certificate.SharedKeys.v31582, maskMove92), (EN.Certificate.SharedKeys.v31621, maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨758, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (2478567) 67108864, #[(⟨6, 758, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6823, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39654, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39918, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05854, maskMove65), (EN.Certificate.SharedKeys.v17949, maskMove93), (EN.Certificate.SharedKeys.v18518, maskMove68), (EN.Certificate.SharedKeys.v18537, maskMove84), (EN.Certificate.SharedKeys.v19340, maskMove69), (EN.Certificate.SharedKeys.v22488, maskMove94), (EN.Certificate.SharedKeys.v22584, maskMove72), (EN.Certificate.SharedKeys.v22595, maskMove86), (EN.Certificate.SharedKeys.v23174, maskMove73), (EN.Certificate.SharedKeys.v25988, maskMove5), (EN.Certificate.SharedKeys.v26166, maskMove6), (EN.Certificate.SharedKeys.v26724, maskMove7), (EN.Certificate.SharedKeys.v26856, maskMove8), (EN.Certificate.SharedKeys.v30307, maskMove13), (EN.Certificate.SharedKeys.v30340, maskMove14), (EN.Certificate.SharedKeys.v30754, maskMove15), (EN.Certificate.SharedKeys.v30794, maskMove16), (EN.Certificate.SharedKeys.v26000, maskMove95), (EN.Certificate.SharedKeys.v26739, maskMove76), (EN.Certificate.SharedKeys.v26189, maskMove88), (EN.Certificate.SharedKeys.v26871, maskMove77), (EN.Certificate.SharedKeys.v30310, maskMove96), (EN.Certificate.SharedKeys.v30758, maskMove80), (EN.Certificate.SharedKeys.v30345, maskMove90), (EN.Certificate.SharedKeys.v30800, maskMove81), (EN.Certificate.SharedKeys.v31396, maskMove21), (EN.Certificate.SharedKeys.v31450, maskMove22), (EN.Certificate.SharedKeys.v31459, maskMove23), (EN.Certificate.SharedKeys.v31505, maskMove24), (EN.Certificate.SharedKeys.v31535, maskMove29), (EN.Certificate.SharedKeys.v31579, maskMove30), (EN.Certificate.SharedKeys.v31582, maskMove92), (EN.Certificate.SharedKeys.v31621, maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex2 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨758, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-5014093) 67108864, #[(⟨6, 758, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6823, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39654, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39918, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05853, maskMove65), (EN.Certificate.SharedKeys.v17960, maskMove97), (EN.Certificate.SharedKeys.v18526, maskMove70), (EN.Certificate.SharedKeys.v18538, maskMove85), (EN.Certificate.SharedKeys.v19347, maskMove71), (EN.Certificate.SharedKeys.v22488, maskMove94), (EN.Certificate.SharedKeys.v22584, maskMove72), (EN.Certificate.SharedKeys.v22595, maskMove86), (EN.Certificate.SharedKeys.v23174, maskMove73), (EN.Certificate.SharedKeys.v25996, maskMove9), (EN.Certificate.SharedKeys.v26183, maskMove10), (EN.Certificate.SharedKeys.v26733, maskMove11), (EN.Certificate.SharedKeys.v26865, maskMove12), (EN.Certificate.SharedKeys.v30307, maskMove13), (EN.Certificate.SharedKeys.v30340, maskMove14), (EN.Certificate.SharedKeys.v30754, maskMove15), (EN.Certificate.SharedKeys.v30794, maskMove16), (EN.Certificate.SharedKeys.v26004, maskMove98), (EN.Certificate.SharedKeys.v26740, maskMove78), (EN.Certificate.SharedKeys.v26191, maskMove89), (EN.Certificate.SharedKeys.v26872, maskMove79), (EN.Certificate.SharedKeys.v30310, maskMove96), (EN.Certificate.SharedKeys.v30758, maskMove80), (EN.Certificate.SharedKeys.v30345, maskMove90), (EN.Certificate.SharedKeys.v30800, maskMove81), (EN.Certificate.SharedKeys.v31401, maskMove99), (EN.Certificate.SharedKeys.v31456, maskMove26), (EN.Certificate.SharedKeys.v31460, maskMove27), (EN.Certificate.SharedKeys.v31510, maskMove82), (EN.Certificate.SharedKeys.v31535, maskMove29), (EN.Certificate.SharedKeys.v31579, maskMove30), (EN.Certificate.SharedKeys.v31582, maskMove92), (EN.Certificate.SharedKeys.v31621, maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex3 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨758, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-282565) 16777216, #[(⟨6, 758, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39532, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05852, maskMove65), (EN.Certificate.SharedKeys.v21906, maskMove1), (EN.Certificate.SharedKeys.v22330, maskMove2), (EN.Certificate.SharedKeys.v24271, maskMove3), (EN.Certificate.SharedKeys.v24339, maskMove4), (EN.Certificate.SharedKeys.v25988, maskMove5), (EN.Certificate.SharedKeys.v26166, maskMove6), (EN.Certificate.SharedKeys.v26724, maskMove7), (EN.Certificate.SharedKeys.v26856, maskMove8), (EN.Certificate.SharedKeys.v25996, maskMove9), (EN.Certificate.SharedKeys.v26183, maskMove10), (EN.Certificate.SharedKeys.v26733, maskMove11), (EN.Certificate.SharedKeys.v26865, maskMove12), (EN.Certificate.SharedKeys.v30307, maskMove13), (EN.Certificate.SharedKeys.v30340, maskMove14), (EN.Certificate.SharedKeys.v30754, maskMove15), (EN.Certificate.SharedKeys.v30794, maskMove16), (EN.Certificate.SharedKeys.v31304, maskMove17), (EN.Certificate.SharedKeys.v31336, maskMove18), (EN.Certificate.SharedKeys.v31339, maskMove91), (EN.Certificate.SharedKeys.v31370, maskMove20), (EN.Certificate.SharedKeys.v31396, maskMove21), (EN.Certificate.SharedKeys.v31450, maskMove22), (EN.Certificate.SharedKeys.v31459, maskMove23), (EN.Certificate.SharedKeys.v31505, maskMove24), (EN.Certificate.SharedKeys.v31401, maskMove99), (EN.Certificate.SharedKeys.v31456, maskMove26), (EN.Certificate.SharedKeys.v31460, maskMove27), (EN.Certificate.SharedKeys.v31510, maskMove82), (EN.Certificate.SharedKeys.v31535, maskMove29), (EN.Certificate.SharedKeys.v31579, maskMove30), (EN.Certificate.SharedKeys.v31582, maskMove92), (EN.Certificate.SharedKeys.v31621, maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex4 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨758, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-703677) 16777216, #[(⟨6, 758, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39532, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05851, maskMove65), (EN.Certificate.SharedKeys.v21914, maskMove100), (EN.Certificate.SharedKeys.v24278, maskMove74), (EN.Certificate.SharedKeys.v22344, maskMove87), (EN.Certificate.SharedKeys.v24344, maskMove75), (EN.Certificate.SharedKeys.v26000, maskMove95), (EN.Certificate.SharedKeys.v26739, maskMove76), (EN.Certificate.SharedKeys.v26189, maskMove88), (EN.Certificate.SharedKeys.v26871, maskMove77), (EN.Certificate.SharedKeys.v26004, maskMove98), (EN.Certificate.SharedKeys.v26740, maskMove78), (EN.Certificate.SharedKeys.v26191, maskMove89), (EN.Certificate.SharedKeys.v26872, maskMove79), (EN.Certificate.SharedKeys.v30310, maskMove96), (EN.Certificate.SharedKeys.v30758, maskMove80), (EN.Certificate.SharedKeys.v30345, maskMove90), (EN.Certificate.SharedKeys.v30800, maskMove81), (EN.Certificate.SharedKeys.v31304, maskMove17), (EN.Certificate.SharedKeys.v31336, maskMove18), (EN.Certificate.SharedKeys.v31339, maskMove91), (EN.Certificate.SharedKeys.v31370, maskMove20), (EN.Certificate.SharedKeys.v31396, maskMove21), (EN.Certificate.SharedKeys.v31450, maskMove22), (EN.Certificate.SharedKeys.v31459, maskMove23), (EN.Certificate.SharedKeys.v31505, maskMove24), (EN.Certificate.SharedKeys.v31401, maskMove99), (EN.Certificate.SharedKeys.v31456, maskMove26), (EN.Certificate.SharedKeys.v31460, maskMove27), (EN.Certificate.SharedKeys.v31510, maskMove82), (EN.Certificate.SharedKeys.v31535, maskMove29), (EN.Certificate.SharedKeys.v31579, maskMove30), (EN.Certificate.SharedKeys.v31582, maskMove92), (EN.Certificate.SharedKeys.v31621, maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex5 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 1), (0, 2), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-25315) 8388608, #[(⟨4, 31, 0, 1, #[0, 0, 1, 1]⟩, 1), (⟨4, 31, 0, 1, #[0, 0, 2, 1]⟩, -1), (⟨5, 187, 0, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 495, 0, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 0, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 495, 0, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 255, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 511, 0, 2, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00548, maskMove101), (EN.Certificate.SharedKeys.v02103, maskMove102), (EN.Certificate.SharedKeys.v02811, maskMove103), (EN.Certificate.SharedKeys.v02868, maskMove104), (EN.Certificate.SharedKeys.v03293, maskMove105), (EN.Certificate.SharedKeys.v03216, maskMove106), (EN.Certificate.SharedKeys.v03552, maskMove107), (EN.Certificate.SharedKeys.v03565, maskMove108), (EN.Certificate.SharedKeys.v03669, maskMove109)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 1), (0, 2), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-263673) 33554432, #[(⟨4, 31, 0, 1, #[0, 0, 1, 1]⟩, 1), (⟨4, 31, 0, 1, #[0, 0, 1, 2]⟩, -1), (⟨5, 187, 4, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨5, 254, 1, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 495, 0, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 223, 0, 6, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 495, 0, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 255, 0, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 511, 0, 2, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00546, maskMove101), (EN.Certificate.SharedKeys.v02235, maskMove110), (EN.Certificate.SharedKeys.v02847, maskMove111), (EN.Certificate.SharedKeys.v02889, maskMove112), (EN.Certificate.SharedKeys.v03311, maskMove113), (EN.Certificate.SharedKeys.v03216, maskMove106), (EN.Certificate.SharedKeys.v03552, maskMove107), (EN.Certificate.SharedKeys.v03565, maskMove108), (EN.Certificate.SharedKeys.v03669, maskMove109)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 1), (0, 2), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (113289) 16777216, #[(⟨4, 31, 0, 1, #[0, 0, 1, 1]⟩, 1), (⟨4, 31, 0, 1, #[1, 0, 1, 1]⟩, -1), (⟨5, 63, 0, 1, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 223, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 223, 0, 3, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 495, 0, 2, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 127, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 255, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 255, 0, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 511, 0, 2, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00564, maskMove101), (EN.Certificate.SharedKeys.v01470, maskMove114), (EN.Certificate.SharedKeys.v01764, maskMove115), (EN.Certificate.SharedKeys.v02811, maskMove103), (EN.Certificate.SharedKeys.v03293, maskMove105), (EN.Certificate.SharedKeys.v02847, maskMove111), (EN.Certificate.SharedKeys.v03311, maskMove113), (EN.Certificate.SharedKeys.v03552, maskMove107), (EN.Certificate.SharedKeys.v03669, maskMove109)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06352
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06368

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 3
  source := 119
  destination := 63
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 3
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 3
  source := 375
  destination := 223
  witness := ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 3
  source := 383
  destination := 255
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 3
  source := 631
  destination := 223
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 3
  source := 639
  destination := 255
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 3
  source := 887
  destination := 495
  witness := ⟨#[1, 0, 3, 4, 2], #[1, 0, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 3
  source := 895
  destination := 511
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 3
  source := 187
  destination := 187
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 8811
  destination := 758
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 8827
  destination := 766
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 9067
  destination := 1781
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 4
  source := 9083
  destination := 1789
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 10859
  destination := 1781
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 4
  source := 10875
  destination := 1789
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 11115
  destination := 5875
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 4
  source := 11131
  destination := 5879
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 25195
  destination := 5948
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 25211
  destination := 5949
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 25451
  destination := 6010
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 25467
  destination := 6011
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 27243
  destination := 6010
  witness := ⟨#[1, 3, 2, 4, 5, 0], #[5, 0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 27259
  destination := 6011
  witness := ⟨#[1, 3, 2, 4, 5, 0], #[5, 0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 27499
  destination := 6014
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 27515
  destination := 6015
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 635
  destination := 635
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 891
  destination := 763
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 2683
  destination := 763
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 2939
  destination := 1783
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 17019
  destination := 5911
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 4
  source := 17275
  destination := 5943
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 4
  source := 19067
  destination := 5943
  witness := ⟨#[2, 1, 0, 5, 4, 3], #[2, 1, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 4
  source := 19323
  destination := 6007
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 4
  source := 875
  destination := 695
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 4
  source := 2923
  destination := 955
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 4
  source := 17259
  destination := 1885
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 4
  source := 19307
  destination := 2013
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 4
  source := 2667
  destination := 695
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 4
  source := 19051
  destination := 1885
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 4
  source := 17003
  destination := 1780
  witness := ⟨#[3, 1, 2, 4, 0, 5], #[4, 1, 2, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 4
  source := 25467
  destination := 6011
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 4
  source := 27259
  destination := 6011
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 4
  source := 8811
  destination := 758
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 4
  source := 11115
  destination := 5875
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 4
  source := 25195
  destination := 5948
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 4
  source := 25451
  destination := 6010
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 4
  source := 27243
  destination := 6010
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 4
  source := 2923
  destination := 955
  witness := ⟨#[2, 0, 1, 5, 3, 4], #[1, 2, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 4
  source := 758
  destination := 758
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 2550
  destination := 2550
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 3574
  destination := 3054
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 18934
  destination := 6894
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 19958
  destination := 7150
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 133622
  destination := 6894
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 134646
  destination := 7150
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 150006
  destination := 39662
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 151030
  destination := 39918
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 526838
  destination := 39548
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 527862
  destination := 41966
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 543222
  destination := 43894
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 544246
  destination := 44014
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 657910
  destination := 43894
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 658934
  destination := 44014
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 674294
  destination := 48045
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 675318
  destination := 48109
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 1051126
  destination := 41964
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 1052150
  destination := 41966
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 1067510
  destination := 44012
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 1068534
  destination := 44014
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1182198
  destination := 44012
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1183222
  destination := 44014
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1198582
  destination := 48108
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1199606
  destination := 48109
  witness := ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1575414
  destination := 48561
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1576438
  destination := 48563
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1591798
  destination := 48565
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1592822
  destination := 48567
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1706486
  destination := 48565
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1707510
  destination := 48567
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1722870
  destination := 48573
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 1723894
  destination := 48575
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 3542
  destination := 2550
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 19926
  destination := 6894
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 134614
  destination := 6894
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 150998
  destination := 39662
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 527830
  destination := 41964
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 544214
  destination := 44012
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 658902
  destination := 44012
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 675286
  destination := 48108
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 1052118
  destination := 39548
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 1068502
  destination := 43894
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 1183190
  destination := 43894
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 1199574
  destination := 48045
  witness := ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 1576406
  destination := 48561
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 1592790
  destination := 48565
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 1707478
  destination := 48565
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 1723862
  destination := 48573
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 18902
  destination := 6823
  witness := ⟨#[1, 2, 0, 3, 4, 5, 6], #[2, 0, 1, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 149974
  destination := 39654
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 543190
  destination := 43889
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 5
  source := 674262
  destination := 48044
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 5
  source := 1067478
  destination := 43889
  witness := ⟨#[2, 0, 1, 5, 6, 3, 4], #[1, 2, 0, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 5
  source := 1198550
  destination := 48044
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 5
  source := 1591766
  destination := 48564
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 5
  source := 1722838
  destination := 48572
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 5
  source := 133590
  destination := 6823
  witness := ⟨#[1, 2, 3, 0, 4, 5, 6], #[3, 0, 1, 2, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 5
  source := 657878
  destination := 43889
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 5
  source := 1182166
  destination := 43889
  witness := ⟨#[2, 0, 5, 1, 6, 3, 4], #[1, 3, 0, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 5
  source := 1706454
  destination := 48564
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 5
  source := 526806
  destination := 39532
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 5
  source := 1575382
  destination := 48560
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 1), (0, 2), #[0, 0, 1, 1]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-1874903) 67108864, #[(⟨4, 31, 0, 1, #[0, 0, 1, 1]⟩, 1), (⟨4, 31, 0, 1, #[0, 1, 1, 1]⟩, -1), (⟨5, 63, 0, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨5, 223, 0, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 223, 0, 6, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 495, 0, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 127, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 255, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨5, 255, 0, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨5, 511, 0, 2, #[0, 0, 0, 1, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00554, maskMove0), (EN.Certificate.SharedKeys.v01507, maskMove1), (EN.Certificate.SharedKeys.v01764, maskMove2), (EN.Certificate.SharedKeys.v02868, maskMove3), (EN.Certificate.SharedKeys.v03293, maskMove4), (EN.Certificate.SharedKeys.v02889, maskMove5), (EN.Certificate.SharedKeys.v03311, maskMove6), (EN.Certificate.SharedKeys.v03565, maskMove7), (EN.Certificate.SharedKeys.v03669, maskMove8)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨187, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (49703) 4194304, #[(⟨5, 187, 4, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 4, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 758, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5875, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5879, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 9, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 9, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6011, 9, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02223, maskMove9), (EN.Certificate.SharedKeys.v05863, maskMove10), (EN.Certificate.SharedKeys.v06791, maskMove11), (EN.Certificate.SharedKeys.v08814, maskMove12), (EN.Certificate.SharedKeys.v09308, maskMove13), (EN.Certificate.SharedKeys.v08856, maskMove14), (EN.Certificate.SharedKeys.v09335, maskMove15), (EN.Certificate.SharedKeys.v12092, maskMove16), (EN.Certificate.SharedKeys.v12212, maskMove17), (EN.Certificate.SharedKeys.v12795, maskMove18), (EN.Certificate.SharedKeys.v13021, maskMove19), (EN.Certificate.SharedKeys.v13608, maskMove20), (EN.Certificate.SharedKeys.v13811, maskMove21), (EN.Certificate.SharedKeys.v13613, maskMove22), (EN.Certificate.SharedKeys.v13816, maskMove23), (EN.Certificate.SharedKeys.v14033, maskMove24), (EN.Certificate.SharedKeys.v14309, maskMove25)]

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
  replayPatternAt 3 ⟨187, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (72277) 16777216, #[(⟨5, 187, 4, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 4, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 635, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 766, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5911, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 9, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 9, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6007, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02235, maskMove9), (EN.Certificate.SharedKeys.v04627, maskMove26), (EN.Certificate.SharedKeys.v06595, maskMove27), (EN.Certificate.SharedKeys.v06609, maskMove28), (EN.Certificate.SharedKeys.v09043, maskMove29), (EN.Certificate.SharedKeys.v06791, maskMove11), (EN.Certificate.SharedKeys.v09308, maskMove13), (EN.Certificate.SharedKeys.v09335, maskMove15), (EN.Certificate.SharedKeys.v12212, maskMove17), (EN.Certificate.SharedKeys.v12430, maskMove30), (EN.Certificate.SharedKeys.v12608, maskMove31), (EN.Certificate.SharedKeys.v12622, maskMove32), (EN.Certificate.SharedKeys.v13402, maskMove33), (EN.Certificate.SharedKeys.v13021, maskMove19), (EN.Certificate.SharedKeys.v13811, maskMove21), (EN.Certificate.SharedKeys.v13816, maskMove23), (EN.Certificate.SharedKeys.v14309, maskMove25)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨187, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-1535) 33554432, #[(⟨5, 187, 4, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 4, 5, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 695, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6007, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02230, maskMove9), (EN.Certificate.SharedKeys.v05272, maskMove34), (EN.Certificate.SharedKeys.v06595, maskMove27), (EN.Certificate.SharedKeys.v07487, maskMove35), (EN.Certificate.SharedKeys.v09043, maskMove29), (EN.Certificate.SharedKeys.v08814, maskMove12), (EN.Certificate.SharedKeys.v09308, maskMove13), (EN.Certificate.SharedKeys.v12092, maskMove16), (EN.Certificate.SharedKeys.v12212, maskMove17), (EN.Certificate.SharedKeys.v09821, maskMove36), (EN.Certificate.SharedKeys.v12608, maskMove31), (EN.Certificate.SharedKeys.v10984, maskMove37), (EN.Certificate.SharedKeys.v13402, maskMove33), (EN.Certificate.SharedKeys.v13608, maskMove20), (EN.Certificate.SharedKeys.v13811, maskMove21), (EN.Certificate.SharedKeys.v14033, maskMove24), (EN.Certificate.SharedKeys.v14309, maskMove25)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨187, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-2461549) 67108864, #[(⟨5, 187, 4, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 4, 5, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 695, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1783, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 9, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 9, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6007, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02226, maskMove9), (EN.Certificate.SharedKeys.v05300, maskMove38), (EN.Certificate.SharedKeys.v06609, maskMove28), (EN.Certificate.SharedKeys.v07487, maskMove35), (EN.Certificate.SharedKeys.v09043, maskMove29), (EN.Certificate.SharedKeys.v08856, maskMove14), (EN.Certificate.SharedKeys.v09335, maskMove15), (EN.Certificate.SharedKeys.v12092, maskMove16), (EN.Certificate.SharedKeys.v12212, maskMove17), (EN.Certificate.SharedKeys.v09835, maskMove39), (EN.Certificate.SharedKeys.v12622, maskMove32), (EN.Certificate.SharedKeys.v10984, maskMove37), (EN.Certificate.SharedKeys.v13402, maskMove33), (EN.Certificate.SharedKeys.v13613, maskMove22), (EN.Certificate.SharedKeys.v13816, maskMove23), (EN.Certificate.SharedKeys.v14033, maskMove24), (EN.Certificate.SharedKeys.v14309, maskMove25)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨187, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-246439) 33554432, #[(⟨5, 187, 4, 5, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 4, 5, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1780, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 9, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 9, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 9, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 2013, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6007, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02222, maskMove9), (EN.Certificate.SharedKeys.v08611, maskMove40), (EN.Certificate.SharedKeys.v12430, maskMove30), (EN.Certificate.SharedKeys.v09821, maskMove36), (EN.Certificate.SharedKeys.v12608, maskMove31), (EN.Certificate.SharedKeys.v09835, maskMove39), (EN.Certificate.SharedKeys.v12622, maskMove32), (EN.Certificate.SharedKeys.v10984, maskMove37), (EN.Certificate.SharedKeys.v13402, maskMove33), (EN.Certificate.SharedKeys.v12795, maskMove18), (EN.Certificate.SharedKeys.v13021, maskMove19), (EN.Certificate.SharedKeys.v13608, maskMove20), (EN.Certificate.SharedKeys.v13811, maskMove21), (EN.Certificate.SharedKeys.v13613, maskMove22), (EN.Certificate.SharedKeys.v13816, maskMove23), (EN.Certificate.SharedKeys.v14033, maskMove24), (EN.Certificate.SharedKeys.v14309, maskMove25)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1044417) 67108864, #[(⟨5, 187, 0, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 0, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 635, 0, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 766, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1789, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5911, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 2, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 1, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6011, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6015, 5, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02103, maskMove9), (EN.Certificate.SharedKeys.v04580, maskMove26), (EN.Certificate.SharedKeys.v06434, maskMove27), (EN.Certificate.SharedKeys.v06483, maskMove28), (EN.Certificate.SharedKeys.v08937, maskMove29), (EN.Certificate.SharedKeys.v06708, maskMove11), (EN.Certificate.SharedKeys.v09207, maskMove13), (EN.Certificate.SharedKeys.v09248, maskMove15), (EN.Certificate.SharedKeys.v12157, maskMove17), (EN.Certificate.SharedKeys.v12391, maskMove30), (EN.Certificate.SharedKeys.v12594, maskMove31), (EN.Certificate.SharedKeys.v12615, maskMove32), (EN.Certificate.SharedKeys.v13395, maskMove33), (EN.Certificate.SharedKeys.v12926, maskMove19), (EN.Certificate.SharedKeys.v13711, maskMove41), (EN.Certificate.SharedKeys.v13758, maskMove42), (EN.Certificate.SharedKeys.v14263, maskMove25)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-411965) 16777216, #[(⟨5, 187, 0, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 0, 4, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 758, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 2, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6010, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6014, 5, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02091, maskMove9), (EN.Certificate.SharedKeys.v05862, maskMove43), (EN.Certificate.SharedKeys.v06708, maskMove11), (EN.Certificate.SharedKeys.v08688, maskMove12), (EN.Certificate.SharedKeys.v09207, maskMove13), (EN.Certificate.SharedKeys.v08737, maskMove14), (EN.Certificate.SharedKeys.v09248, maskMove15), (EN.Certificate.SharedKeys.v12038, maskMove44), (EN.Certificate.SharedKeys.v12157, maskMove17), (EN.Certificate.SharedKeys.v12793, maskMove45), (EN.Certificate.SharedKeys.v12926, maskMove19), (EN.Certificate.SharedKeys.v13508, maskMove46), (EN.Certificate.SharedKeys.v13711, maskMove41), (EN.Certificate.SharedKeys.v13555, maskMove47), (EN.Certificate.SharedKeys.v13758, maskMove42), (EN.Certificate.SharedKeys.v13987, maskMove24), (EN.Certificate.SharedKeys.v14263, maskMove25)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-455225) 33554432, #[(⟨5, 187, 0, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 0, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 695, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 0, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 1, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 5, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02098, maskMove9), (EN.Certificate.SharedKeys.v05223, maskMove34), (EN.Certificate.SharedKeys.v06434, maskMove27), (EN.Certificate.SharedKeys.v07480, maskMove48), (EN.Certificate.SharedKeys.v08937, maskMove29), (EN.Certificate.SharedKeys.v08688, maskMove12), (EN.Certificate.SharedKeys.v09207, maskMove13), (EN.Certificate.SharedKeys.v12038, maskMove44), (EN.Certificate.SharedKeys.v12157, maskMove17), (EN.Certificate.SharedKeys.v09807, maskMove36), (EN.Certificate.SharedKeys.v12594, maskMove31), (EN.Certificate.SharedKeys.v10977, maskMove37), (EN.Certificate.SharedKeys.v13395, maskMove33), (EN.Certificate.SharedKeys.v13508, maskMove46), (EN.Certificate.SharedKeys.v13711, maskMove41), (EN.Certificate.SharedKeys.v13987, maskMove24), (EN.Certificate.SharedKeys.v14263, maskMove25)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-1081107) 67108864, #[(⟨5, 187, 0, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 0, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 695, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 5, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02094, maskMove9), (EN.Certificate.SharedKeys.v05286, maskMove38), (EN.Certificate.SharedKeys.v06483, maskMove28), (EN.Certificate.SharedKeys.v07480, maskMove48), (EN.Certificate.SharedKeys.v08937, maskMove29), (EN.Certificate.SharedKeys.v08737, maskMove14), (EN.Certificate.SharedKeys.v09248, maskMove15), (EN.Certificate.SharedKeys.v12038, maskMove44), (EN.Certificate.SharedKeys.v12157, maskMove17), (EN.Certificate.SharedKeys.v09828, maskMove39), (EN.Certificate.SharedKeys.v12615, maskMove32), (EN.Certificate.SharedKeys.v10977, maskMove37), (EN.Certificate.SharedKeys.v13395, maskMove33), (EN.Certificate.SharedKeys.v13555, maskMove47), (EN.Certificate.SharedKeys.v13758, maskMove42), (EN.Certificate.SharedKeys.v13987, maskMove24), (EN.Certificate.SharedKeys.v14263, maskMove25)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (1, 2), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-261029) 16777216, #[(⟨5, 187, 0, 4, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 0, 4, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1780, 5, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5911, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 2, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 1, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6010, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 0, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6014, 5, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 5, 9, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02090, maskMove9), (EN.Certificate.SharedKeys.v08604, maskMove40), (EN.Certificate.SharedKeys.v12391, maskMove30), (EN.Certificate.SharedKeys.v09807, maskMove36), (EN.Certificate.SharedKeys.v12594, maskMove31), (EN.Certificate.SharedKeys.v09828, maskMove39), (EN.Certificate.SharedKeys.v12615, maskMove32), (EN.Certificate.SharedKeys.v10977, maskMove37), (EN.Certificate.SharedKeys.v13395, maskMove33), (EN.Certificate.SharedKeys.v12793, maskMove45), (EN.Certificate.SharedKeys.v12926, maskMove19), (EN.Certificate.SharedKeys.v13508, maskMove46), (EN.Certificate.SharedKeys.v13711, maskMove41), (EN.Certificate.SharedKeys.v13555, maskMove47), (EN.Certificate.SharedKeys.v13758, maskMove42), (EN.Certificate.SharedKeys.v13987, maskMove24), (EN.Certificate.SharedKeys.v14263, maskMove25)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨758, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-89395) 67108864, #[(⟨6, 758, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39918, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05863, maskMove49), (EN.Certificate.SharedKeys.v16472, maskMove50), (EN.Certificate.SharedKeys.v17244, maskMove51), (EN.Certificate.SharedKeys.v18519, maskMove52), (EN.Certificate.SharedKeys.v19341, maskMove53), (EN.Certificate.SharedKeys.v18527, maskMove54), (EN.Certificate.SharedKeys.v19348, maskMove55), (EN.Certificate.SharedKeys.v22585, maskMove56), (EN.Certificate.SharedKeys.v23175, maskMove57), (EN.Certificate.SharedKeys.v22334, maskMove58), (EN.Certificate.SharedKeys.v24341, maskMove59), (EN.Certificate.SharedKeys.v26169, maskMove60), (EN.Certificate.SharedKeys.v26859, maskMove61), (EN.Certificate.SharedKeys.v26186, maskMove62), (EN.Certificate.SharedKeys.v26868, maskMove63), (EN.Certificate.SharedKeys.v30341, maskMove64), (EN.Certificate.SharedKeys.v30795, maskMove65), (EN.Certificate.SharedKeys.v24289, maskMove66), (EN.Certificate.SharedKeys.v24357, maskMove67), (EN.Certificate.SharedKeys.v26757, maskMove68), (EN.Certificate.SharedKeys.v26889, maskMove69), (EN.Certificate.SharedKeys.v26762, maskMove70), (EN.Certificate.SharedKeys.v26894, maskMove71), (EN.Certificate.SharedKeys.v30771, maskMove72), (EN.Certificate.SharedKeys.v30823, maskMove73), (EN.Certificate.SharedKeys.v31337, maskMove74), (EN.Certificate.SharedKeys.v31371, maskMove75), (EN.Certificate.SharedKeys.v31451, maskMove76), (EN.Certificate.SharedKeys.v31506, maskMove77), (EN.Certificate.SharedKeys.v31457, maskMove78), (EN.Certificate.SharedKeys.v31511, maskMove79), (EN.Certificate.SharedKeys.v31580, maskMove80), (EN.Certificate.SharedKeys.v31622, maskMove81)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨758, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-148011) 16777216, #[(⟨6, 758, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39918, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05862, maskMove49), (EN.Certificate.SharedKeys.v16481, maskMove82), (EN.Certificate.SharedKeys.v17244, maskMove51), (EN.Certificate.SharedKeys.v18545, maskMove83), (EN.Certificate.SharedKeys.v19341, maskMove53), (EN.Certificate.SharedKeys.v18549, maskMove84), (EN.Certificate.SharedKeys.v19348, maskMove55), (EN.Certificate.SharedKeys.v22602, maskMove85), (EN.Certificate.SharedKeys.v23175, maskMove57), (EN.Certificate.SharedKeys.v24275, maskMove86), (EN.Certificate.SharedKeys.v24341, maskMove59), (EN.Certificate.SharedKeys.v26727, maskMove87), (EN.Certificate.SharedKeys.v26859, maskMove61), (EN.Certificate.SharedKeys.v26736, maskMove88), (EN.Certificate.SharedKeys.v26868, maskMove63), (EN.Certificate.SharedKeys.v30755, maskMove89), (EN.Certificate.SharedKeys.v30795, maskMove65), (EN.Certificate.SharedKeys.v22355, maskMove90), (EN.Certificate.SharedKeys.v24357, maskMove67), (EN.Certificate.SharedKeys.v26199, maskMove91), (EN.Certificate.SharedKeys.v26889, maskMove69), (EN.Certificate.SharedKeys.v26208, maskMove92), (EN.Certificate.SharedKeys.v26894, maskMove71), (EN.Certificate.SharedKeys.v30362, maskMove93), (EN.Certificate.SharedKeys.v30823, maskMove73), (EN.Certificate.SharedKeys.v31345, maskMove94), (EN.Certificate.SharedKeys.v31371, maskMove75), (EN.Certificate.SharedKeys.v31466, maskMove95), (EN.Certificate.SharedKeys.v31506, maskMove77), (EN.Certificate.SharedKeys.v31469, maskMove96), (EN.Certificate.SharedKeys.v31511, maskMove79), (EN.Certificate.SharedKeys.v31588, maskMove97), (EN.Certificate.SharedKeys.v31622, maskMove81)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex1 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨758, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-365265) 33554432, #[(⟨6, 758, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6823, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39654, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39918, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05861, maskMove49), (EN.Certificate.SharedKeys.v17944, maskMove98), (EN.Certificate.SharedKeys.v18519, maskMove52), (EN.Certificate.SharedKeys.v18545, maskMove83), (EN.Certificate.SharedKeys.v19341, maskMove53), (EN.Certificate.SharedKeys.v22489, maskMove99), (EN.Certificate.SharedKeys.v22585, maskMove56), (EN.Certificate.SharedKeys.v22602, maskMove85), (EN.Certificate.SharedKeys.v23175, maskMove57), (EN.Certificate.SharedKeys.v25987, maskMove100), (EN.Certificate.SharedKeys.v26169, maskMove60), (EN.Certificate.SharedKeys.v26727, maskMove87), (EN.Certificate.SharedKeys.v26859, maskMove61), (EN.Certificate.SharedKeys.v30308, maskMove101), (EN.Certificate.SharedKeys.v30341, maskMove64), (EN.Certificate.SharedKeys.v30755, maskMove89), (EN.Certificate.SharedKeys.v30795, maskMove65), (EN.Certificate.SharedKeys.v26008, maskMove102), (EN.Certificate.SharedKeys.v26757, maskMove68), (EN.Certificate.SharedKeys.v26199, maskMove91), (EN.Certificate.SharedKeys.v26889, maskMove69), (EN.Certificate.SharedKeys.v30319, maskMove103), (EN.Certificate.SharedKeys.v30771, maskMove72), (EN.Certificate.SharedKeys.v30362, maskMove93), (EN.Certificate.SharedKeys.v30823, maskMove73), (EN.Certificate.SharedKeys.v31397, maskMove104), (EN.Certificate.SharedKeys.v31451, maskMove76), (EN.Certificate.SharedKeys.v31466, maskMove95), (EN.Certificate.SharedKeys.v31506, maskMove77), (EN.Certificate.SharedKeys.v31536, maskMove105), (EN.Certificate.SharedKeys.v31580, maskMove80), (EN.Certificate.SharedKeys.v31588, maskMove97), (EN.Certificate.SharedKeys.v31622, maskMove81)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex2 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨758, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-50533) 4194304, #[(⟨6, 758, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6823, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39654, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39918, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05860, maskMove49), (EN.Certificate.SharedKeys.v17952, maskMove106), (EN.Certificate.SharedKeys.v18527, maskMove54), (EN.Certificate.SharedKeys.v18549, maskMove84), (EN.Certificate.SharedKeys.v19348, maskMove55), (EN.Certificate.SharedKeys.v22489, maskMove99), (EN.Certificate.SharedKeys.v22585, maskMove56), (EN.Certificate.SharedKeys.v22602, maskMove85), (EN.Certificate.SharedKeys.v23175, maskMove57), (EN.Certificate.SharedKeys.v25995, maskMove107), (EN.Certificate.SharedKeys.v26186, maskMove62), (EN.Certificate.SharedKeys.v26736, maskMove88), (EN.Certificate.SharedKeys.v26868, maskMove63), (EN.Certificate.SharedKeys.v30308, maskMove101), (EN.Certificate.SharedKeys.v30341, maskMove64), (EN.Certificate.SharedKeys.v30755, maskMove89), (EN.Certificate.SharedKeys.v30795, maskMove65), (EN.Certificate.SharedKeys.v26019, maskMove108), (EN.Certificate.SharedKeys.v26762, maskMove70), (EN.Certificate.SharedKeys.v26208, maskMove92), (EN.Certificate.SharedKeys.v26894, maskMove71), (EN.Certificate.SharedKeys.v30319, maskMove103), (EN.Certificate.SharedKeys.v30771, maskMove72), (EN.Certificate.SharedKeys.v30362, maskMove93), (EN.Certificate.SharedKeys.v30823, maskMove73), (EN.Certificate.SharedKeys.v31402, maskMove109), (EN.Certificate.SharedKeys.v31457, maskMove78), (EN.Certificate.SharedKeys.v31469, maskMove96), (EN.Certificate.SharedKeys.v31511, maskMove79), (EN.Certificate.SharedKeys.v31536, maskMove105), (EN.Certificate.SharedKeys.v31580, maskMove80), (EN.Certificate.SharedKeys.v31588, maskMove97), (EN.Certificate.SharedKeys.v31622, maskMove81)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex3 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨758, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-916037) 33554432, #[(⟨6, 758, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39532, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05859, maskMove49), (EN.Certificate.SharedKeys.v21910, maskMove110), (EN.Certificate.SharedKeys.v22334, maskMove58), (EN.Certificate.SharedKeys.v24275, maskMove86), (EN.Certificate.SharedKeys.v24341, maskMove59), (EN.Certificate.SharedKeys.v25987, maskMove100), (EN.Certificate.SharedKeys.v26169, maskMove60), (EN.Certificate.SharedKeys.v26727, maskMove87), (EN.Certificate.SharedKeys.v26859, maskMove61), (EN.Certificate.SharedKeys.v25995, maskMove107), (EN.Certificate.SharedKeys.v26186, maskMove62), (EN.Certificate.SharedKeys.v26736, maskMove88), (EN.Certificate.SharedKeys.v26868, maskMove63), (EN.Certificate.SharedKeys.v30308, maskMove101), (EN.Certificate.SharedKeys.v30341, maskMove64), (EN.Certificate.SharedKeys.v30755, maskMove89), (EN.Certificate.SharedKeys.v30795, maskMove65), (EN.Certificate.SharedKeys.v31305, maskMove111), (EN.Certificate.SharedKeys.v31337, maskMove74), (EN.Certificate.SharedKeys.v31345, maskMove94), (EN.Certificate.SharedKeys.v31371, maskMove75), (EN.Certificate.SharedKeys.v31397, maskMove104), (EN.Certificate.SharedKeys.v31451, maskMove76), (EN.Certificate.SharedKeys.v31466, maskMove95), (EN.Certificate.SharedKeys.v31506, maskMove77), (EN.Certificate.SharedKeys.v31402, maskMove109), (EN.Certificate.SharedKeys.v31457, maskMove78), (EN.Certificate.SharedKeys.v31469, maskMove96), (EN.Certificate.SharedKeys.v31511, maskMove79), (EN.Certificate.SharedKeys.v31536, maskMove105), (EN.Certificate.SharedKeys.v31580, maskMove80), (EN.Certificate.SharedKeys.v31588, maskMove97), (EN.Certificate.SharedKeys.v31622, maskMove81)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06368
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06384

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 4
  source := 758
  destination := 758
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 5
  source := 1051094
  destination := 39532
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 1051126
  destination := 41964
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 1052118
  destination := 39548
  witness := ⟨#[2, 0, 3, 4, 6, 1, 5], #[1, 5, 0, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 1052150
  destination := 41966
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 1067478
  destination := 43889
  witness := ⟨#[2, 0, 1, 5, 6, 3, 4], #[1, 2, 0, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 1067510
  destination := 44012
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 1068502
  destination := 43894
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 1068534
  destination := 44014
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 1182166
  destination := 43889
  witness := ⟨#[2, 0, 5, 1, 6, 3, 4], #[1, 3, 0, 5, 6, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 1182198
  destination := 44012
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 1183190
  destination := 43894
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 1183222
  destination := 44014
  witness := ⟨#[1, 0, 4, 3, 6, 5, 2], #[1, 0, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 1198550
  destination := 48044
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 1198582
  destination := 48108
  witness := ⟨#[1, 0, 3, 4, 6, 5, 2], #[1, 0, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 1199574
  destination := 48045
  witness := ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 1199606
  destination := 48109
  witness := ⟨#[2, 0, 3, 4, 6, 5, 1], #[1, 6, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1575382
  destination := 48560
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1575414
  destination := 48561
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1576406
  destination := 48561
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1576438
  destination := 48563
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1591766
  destination := 48564
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1591798
  destination := 48565
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1592790
  destination := 48565
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1592822
  destination := 48567
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1706454
  destination := 48564
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1706486
  destination := 48565
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1707478
  destination := 48565
  witness := ⟨#[2, 1, 4, 3, 6, 5, 0], #[6, 1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1707510
  destination := 48567
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1722838
  destination := 48572
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1722870
  destination := 48573
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1723862
  destination := 48573
  witness := ⟨#[2, 1, 3, 4, 6, 5, 0], #[6, 1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1723894
  destination := 48575
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 3
  source := 187
  destination := 187
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 4
  source := 635
  destination := 635
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 4
  source := 891
  destination := 763
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 4
  source := 2683
  destination := 763
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 4
  source := 2939
  destination := 1783
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 4
  source := 8827
  destination := 766
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 4
  source := 9083
  destination := 1789
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 4
  source := 10875
  destination := 1789
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 4
  source := 11131
  destination := 5879
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 4
  source := 17019
  destination := 5911
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 4
  source := 17275
  destination := 5943
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 4
  source := 19067
  destination := 5943
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 4
  source := 19323
  destination := 6007
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 4
  source := 25211
  destination := 5949
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 4
  source := 25467
  destination := 6011
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 4
  source := 27259
  destination := 6011
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 4
  source := 27515
  destination := 6015
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 4
  source := 8811
  destination := 758
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 4
  source := 9067
  destination := 1781
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 4
  source := 10859
  destination := 1781
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 4
  source := 11115
  destination := 5875
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 4
  source := 25195
  destination := 5948
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 25451
  destination := 6010
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 4
  source := 27243
  destination := 6010
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 4
  source := 27499
  destination := 6014
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 3
  source := 187
  destination := 187
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 875
  destination := 695
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 2923
  destination := 955
  witness := ⟨#[2, 0, 1, 5, 3, 4], #[1, 2, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 17259
  destination := 1885
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 19307
  destination := 2013
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 17003
  destination := 1780
  witness := ⟨#[3, 1, 2, 4, 0, 5], #[4, 1, 2, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 19051
  destination := 1885
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 2550
  destination := 2550
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 3574
  destination := 3054
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 18934
  destination := 6894
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 19958
  destination := 7150
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 133622
  destination := 6894
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 134646
  destination := 7150
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 150006
  destination := 39662
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 151030
  destination := 39918
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 526838
  destination := 39548
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 527862
  destination := 41966
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 543222
  destination := 43894
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 544246
  destination := 44014
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 657910
  destination := 43894
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 658934
  destination := 44014
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 674294
  destination := 48045
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 675318
  destination := 48109
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 3542
  destination := 2550
  witness := ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 19926
  destination := 6894
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 134614
  destination := 6894
  witness := ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 150998
  destination := 39662
  witness := ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 527830
  destination := 41964
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 544214
  destination := 44012
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 658902
  destination := 44012
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 675286
  destination := 48108
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 758
  destination := 758
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 18902
  destination := 6823
  witness := ⟨#[1, 2, 0, 3, 4, 5, 6], #[2, 0, 1, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 149974
  destination := 39654
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 543190
  destination := 43889
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 674262
  destination := 48044
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 526806
  destination := 39532
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 657878
  destination := 43889
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 758
  destination := 758
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 758
  destination := 758
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨758, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (237155) 67108864, #[(⟨6, 758, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39532, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05858, maskMove0), (EN.Certificate.SharedKeys.v21925, maskMove1), (EN.Certificate.SharedKeys.v24289, maskMove2), (EN.Certificate.SharedKeys.v22355, maskMove3), (EN.Certificate.SharedKeys.v24357, maskMove4), (EN.Certificate.SharedKeys.v26008, maskMove5), (EN.Certificate.SharedKeys.v26757, maskMove6), (EN.Certificate.SharedKeys.v26199, maskMove7), (EN.Certificate.SharedKeys.v26889, maskMove8), (EN.Certificate.SharedKeys.v26019, maskMove9), (EN.Certificate.SharedKeys.v26762, maskMove10), (EN.Certificate.SharedKeys.v26208, maskMove11), (EN.Certificate.SharedKeys.v26894, maskMove12), (EN.Certificate.SharedKeys.v30319, maskMove13), (EN.Certificate.SharedKeys.v30771, maskMove14), (EN.Certificate.SharedKeys.v30362, maskMove15), (EN.Certificate.SharedKeys.v30823, maskMove16), (EN.Certificate.SharedKeys.v31305, maskMove17), (EN.Certificate.SharedKeys.v31337, maskMove18), (EN.Certificate.SharedKeys.v31345, maskMove19), (EN.Certificate.SharedKeys.v31371, maskMove20), (EN.Certificate.SharedKeys.v31397, maskMove21), (EN.Certificate.SharedKeys.v31451, maskMove22), (EN.Certificate.SharedKeys.v31466, maskMove23), (EN.Certificate.SharedKeys.v31506, maskMove24), (EN.Certificate.SharedKeys.v31402, maskMove25), (EN.Certificate.SharedKeys.v31457, maskMove26), (EN.Certificate.SharedKeys.v31469, maskMove27), (EN.Certificate.SharedKeys.v31511, maskMove28), (EN.Certificate.SharedKeys.v31536, maskMove29), (EN.Certificate.SharedKeys.v31580, maskMove30), (EN.Certificate.SharedKeys.v31588, maskMove31), (EN.Certificate.SharedKeys.v31622, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex5 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-4299475) 67108864, #[(⟨5, 187, 3, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 635, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 766, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1789, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1783, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5911, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6011, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6007, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02162, maskMove33), (EN.Certificate.SharedKeys.v04599, maskMove34), (EN.Certificate.SharedKeys.v06553, maskMove35), (EN.Certificate.SharedKeys.v06553, maskMove36), (EN.Certificate.SharedKeys.v09004, maskMove37), (EN.Certificate.SharedKeys.v06745, maskMove38), (EN.Certificate.SharedKeys.v09275, maskMove39), (EN.Certificate.SharedKeys.v09275, maskMove40), (EN.Certificate.SharedKeys.v12183, maskMove41), (EN.Certificate.SharedKeys.v12337, maskMove42), (EN.Certificate.SharedKeys.v12712, maskMove43), (EN.Certificate.SharedKeys.v12712, maskMove44), (EN.Certificate.SharedKeys.v13445, maskMove45), (EN.Certificate.SharedKeys.v12932, maskMove46), (EN.Certificate.SharedKeys.v13772, maskMove47), (EN.Certificate.SharedKeys.v13772, maskMove48), (EN.Certificate.SharedKeys.v14284, maskMove49)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-6432075) 67108864, #[(⟨5, 187, 3, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 3, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 758, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1789, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 5875, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6011, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6014, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02154, maskMove33), (EN.Certificate.SharedKeys.v05868, maskMove50), (EN.Certificate.SharedKeys.v06745, maskMove38), (EN.Certificate.SharedKeys.v08765, maskMove51), (EN.Certificate.SharedKeys.v09275, maskMove39), (EN.Certificate.SharedKeys.v08765, maskMove52), (EN.Certificate.SharedKeys.v09275, maskMove40), (EN.Certificate.SharedKeys.v12064, maskMove53), (EN.Certificate.SharedKeys.v12183, maskMove41), (EN.Certificate.SharedKeys.v12799, maskMove54), (EN.Certificate.SharedKeys.v12932, maskMove46), (EN.Certificate.SharedKeys.v13569, maskMove55), (EN.Certificate.SharedKeys.v13772, maskMove47), (EN.Certificate.SharedKeys.v13569, maskMove56), (EN.Certificate.SharedKeys.v13772, maskMove48), (EN.Certificate.SharedKeys.v14008, maskMove57), (EN.Certificate.SharedKeys.v14284, maskMove49)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-184037) 67108864, #[(⟨5, 187, 3, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 3, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 695, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02157, maskMove58), (EN.Certificate.SharedKeys.v05391, maskMove59), (EN.Certificate.SharedKeys.v06553, maskMove35), (EN.Certificate.SharedKeys.v07560, maskMove60), (EN.Certificate.SharedKeys.v09004, maskMove37), (EN.Certificate.SharedKeys.v08765, maskMove51), (EN.Certificate.SharedKeys.v09275, maskMove39), (EN.Certificate.SharedKeys.v12064, maskMove53), (EN.Certificate.SharedKeys.v12183, maskMove41), (EN.Certificate.SharedKeys.v10031, maskMove61), (EN.Certificate.SharedKeys.v12712, maskMove43), (EN.Certificate.SharedKeys.v11066, maskMove62), (EN.Certificate.SharedKeys.v13445, maskMove45), (EN.Certificate.SharedKeys.v13569, maskMove55), (EN.Certificate.SharedKeys.v13772, maskMove47), (EN.Certificate.SharedKeys.v14008, maskMove57), (EN.Certificate.SharedKeys.v14284, maskMove49)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-184037) 67108864, #[(⟨5, 187, 3, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 3, 3, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 695, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 763, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1781, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1789, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 955, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 1783, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5875, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5879, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1885, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5943, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6010, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 2013, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-1704811) 67108864, #[(⟨5, 187, 3, 3, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 187, 3, 3, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 1780, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5911, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5948, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5943, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6010, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 6011, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 2013, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6007, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6014, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6015, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02153, maskMove33), (EN.Certificate.SharedKeys.v08540, maskMove63), (EN.Certificate.SharedKeys.v12337, maskMove42), (EN.Certificate.SharedKeys.v10031, maskMove61), (EN.Certificate.SharedKeys.v12712, maskMove43), (EN.Certificate.SharedKeys.v10031, maskMove64), (EN.Certificate.SharedKeys.v12712, maskMove44), (EN.Certificate.SharedKeys.v11066, maskMove62), (EN.Certificate.SharedKeys.v13445, maskMove45), (EN.Certificate.SharedKeys.v12799, maskMove54), (EN.Certificate.SharedKeys.v12932, maskMove46), (EN.Certificate.SharedKeys.v13569, maskMove55), (EN.Certificate.SharedKeys.v13772, maskMove47), (EN.Certificate.SharedKeys.v13569, maskMove56), (EN.Certificate.SharedKeys.v13772, maskMove48), (EN.Certificate.SharedKeys.v14008, maskMove57), (EN.Certificate.SharedKeys.v14284, maskMove49)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨758, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-961521) 33554432, #[(⟨6, 758, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7150, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39662, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39918, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44014, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48045, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44014, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48108, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48567, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48573, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05869, maskMove0), (EN.Certificate.SharedKeys.v16473, maskMove65), (EN.Certificate.SharedKeys.v17250, maskMove66), (EN.Certificate.SharedKeys.v18536, maskMove67), (EN.Certificate.SharedKeys.v19350, maskMove68), (EN.Certificate.SharedKeys.v18536, maskMove69), (EN.Certificate.SharedKeys.v19350, maskMove70), (EN.Certificate.SharedKeys.v22594, maskMove71), (EN.Certificate.SharedKeys.v23177, maskMove72), (EN.Certificate.SharedKeys.v22341, maskMove73), (EN.Certificate.SharedKeys.v24342, maskMove74), (EN.Certificate.SharedKeys.v26188, maskMove75), (EN.Certificate.SharedKeys.v26869, maskMove76), (EN.Certificate.SharedKeys.v26188, maskMove77), (EN.Certificate.SharedKeys.v26869, maskMove78), (EN.Certificate.SharedKeys.v30342, maskMove79), (EN.Certificate.SharedKeys.v30796, maskMove80), (EN.Certificate.SharedKeys.v24281, maskMove2), (EN.Certificate.SharedKeys.v24358, maskMove4), (EN.Certificate.SharedKeys.v26763, maskMove6), (EN.Certificate.SharedKeys.v26895, maskMove8), (EN.Certificate.SharedKeys.v26763, maskMove10), (EN.Certificate.SharedKeys.v26895, maskMove12), (EN.Certificate.SharedKeys.v30772, maskMove14), (EN.Certificate.SharedKeys.v30824, maskMove16), (EN.Certificate.SharedKeys.v31338, maskMove18), (EN.Certificate.SharedKeys.v31372, maskMove20), (EN.Certificate.SharedKeys.v31458, maskMove22), (EN.Certificate.SharedKeys.v31512, maskMove24), (EN.Certificate.SharedKeys.v31458, maskMove26), (EN.Certificate.SharedKeys.v31512, maskMove28), (EN.Certificate.SharedKeys.v31581, maskMove30), (EN.Certificate.SharedKeys.v31623, maskMove32)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨758, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-656579) 8388608, #[(⟨6, 758, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7150, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39662, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39918, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44014, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48108, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44014, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48045, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48567, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48573, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05868, maskMove0), (EN.Certificate.SharedKeys.v16482, maskMove81), (EN.Certificate.SharedKeys.v17250, maskMove66), (EN.Certificate.SharedKeys.v18551, maskMove82), (EN.Certificate.SharedKeys.v19350, maskMove68), (EN.Certificate.SharedKeys.v18551, maskMove83), (EN.Certificate.SharedKeys.v19350, maskMove70), (EN.Certificate.SharedKeys.v22605, maskMove84), (EN.Certificate.SharedKeys.v23177, maskMove72), (EN.Certificate.SharedKeys.v24276, maskMove85), (EN.Certificate.SharedKeys.v24342, maskMove74), (EN.Certificate.SharedKeys.v26737, maskMove86), (EN.Certificate.SharedKeys.v26869, maskMove76), (EN.Certificate.SharedKeys.v26737, maskMove87), (EN.Certificate.SharedKeys.v26869, maskMove78), (EN.Certificate.SharedKeys.v30756, maskMove88), (EN.Certificate.SharedKeys.v30796, maskMove80), (EN.Certificate.SharedKeys.v22346, maskMove3), (EN.Certificate.SharedKeys.v24358, maskMove4), (EN.Certificate.SharedKeys.v26201, maskMove7), (EN.Certificate.SharedKeys.v26895, maskMove8), (EN.Certificate.SharedKeys.v26201, maskMove11), (EN.Certificate.SharedKeys.v26895, maskMove12), (EN.Certificate.SharedKeys.v30363, maskMove15), (EN.Certificate.SharedKeys.v30824, maskMove16), (EN.Certificate.SharedKeys.v31346, maskMove19), (EN.Certificate.SharedKeys.v31372, maskMove20), (EN.Certificate.SharedKeys.v31470, maskMove23), (EN.Certificate.SharedKeys.v31512, maskMove24), (EN.Certificate.SharedKeys.v31470, maskMove27), (EN.Certificate.SharedKeys.v31512, maskMove28), (EN.Certificate.SharedKeys.v31589, maskMove31), (EN.Certificate.SharedKeys.v31623, maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨758, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (390051) 67108864, #[(⟨6, 758, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6823, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39654, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39918, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05867, maskMove89), (EN.Certificate.SharedKeys.v17961, maskMove90), (EN.Certificate.SharedKeys.v18536, maskMove67), (EN.Certificate.SharedKeys.v18551, maskMove82), (EN.Certificate.SharedKeys.v19350, maskMove68), (EN.Certificate.SharedKeys.v22492, maskMove91), (EN.Certificate.SharedKeys.v22594, maskMove71), (EN.Certificate.SharedKeys.v22605, maskMove84), (EN.Certificate.SharedKeys.v23177, maskMove72), (EN.Certificate.SharedKeys.v25999, maskMove92), (EN.Certificate.SharedKeys.v26188, maskMove75), (EN.Certificate.SharedKeys.v26737, maskMove86), (EN.Certificate.SharedKeys.v26869, maskMove76), (EN.Certificate.SharedKeys.v30309, maskMove93), (EN.Certificate.SharedKeys.v30342, maskMove79), (EN.Certificate.SharedKeys.v30756, maskMove88), (EN.Certificate.SharedKeys.v30796, maskMove80), (EN.Certificate.SharedKeys.v26021, maskMove5), (EN.Certificate.SharedKeys.v26763, maskMove6), (EN.Certificate.SharedKeys.v26201, maskMove7), (EN.Certificate.SharedKeys.v26895, maskMove8), (EN.Certificate.SharedKeys.v30320, maskMove13), (EN.Certificate.SharedKeys.v30772, maskMove14), (EN.Certificate.SharedKeys.v30363, maskMove15), (EN.Certificate.SharedKeys.v30824, maskMove16), (EN.Certificate.SharedKeys.v31403, maskMove21), (EN.Certificate.SharedKeys.v31458, maskMove22), (EN.Certificate.SharedKeys.v31470, maskMove23), (EN.Certificate.SharedKeys.v31512, maskMove24), (EN.Certificate.SharedKeys.v31537, maskMove29), (EN.Certificate.SharedKeys.v31581, maskMove30), (EN.Certificate.SharedKeys.v31589, maskMove31), (EN.Certificate.SharedKeys.v31623, maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex2 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (390051) 67108864, #[(⟨6, 758, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6823, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7150, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39654, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39918, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨758, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-2044699) 33554432, #[(⟨6, 758, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39532, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43894, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44012, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44014, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48044, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48565, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48565, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48567, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48572, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05866, maskMove0), (EN.Certificate.SharedKeys.v21911, maskMove94), (EN.Certificate.SharedKeys.v22341, maskMove73), (EN.Certificate.SharedKeys.v24276, maskMove85), (EN.Certificate.SharedKeys.v24342, maskMove74), (EN.Certificate.SharedKeys.v25999, maskMove92), (EN.Certificate.SharedKeys.v26188, maskMove75), (EN.Certificate.SharedKeys.v26737, maskMove86), (EN.Certificate.SharedKeys.v26869, maskMove76), (EN.Certificate.SharedKeys.v25999, maskMove95), (EN.Certificate.SharedKeys.v26188, maskMove77), (EN.Certificate.SharedKeys.v26737, maskMove87), (EN.Certificate.SharedKeys.v26869, maskMove78), (EN.Certificate.SharedKeys.v30309, maskMove93), (EN.Certificate.SharedKeys.v30342, maskMove79), (EN.Certificate.SharedKeys.v30756, maskMove88), (EN.Certificate.SharedKeys.v30796, maskMove80), (EN.Certificate.SharedKeys.v31306, maskMove17), (EN.Certificate.SharedKeys.v31338, maskMove18), (EN.Certificate.SharedKeys.v31346, maskMove19), (EN.Certificate.SharedKeys.v31372, maskMove20), (EN.Certificate.SharedKeys.v31403, maskMove21), (EN.Certificate.SharedKeys.v31458, maskMove22), (EN.Certificate.SharedKeys.v31470, maskMove23), (EN.Certificate.SharedKeys.v31512, maskMove24), (EN.Certificate.SharedKeys.v31403, maskMove25), (EN.Certificate.SharedKeys.v31458, maskMove26), (EN.Certificate.SharedKeys.v31470, maskMove27), (EN.Certificate.SharedKeys.v31512, maskMove28), (EN.Certificate.SharedKeys.v31537, maskMove29), (EN.Certificate.SharedKeys.v31581, maskMove30), (EN.Certificate.SharedKeys.v31589, maskMove31), (EN.Certificate.SharedKeys.v31623, maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex4 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨758, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-464523) 67108864, #[(⟨6, 758, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39532, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44012, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43894, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44014, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48044, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48108, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48045, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48565, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48565, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48567, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48572, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05865, maskMove0), (EN.Certificate.SharedKeys.v21916, maskMove1), (EN.Certificate.SharedKeys.v24281, maskMove2), (EN.Certificate.SharedKeys.v22346, maskMove3), (EN.Certificate.SharedKeys.v24358, maskMove4), (EN.Certificate.SharedKeys.v26021, maskMove5), (EN.Certificate.SharedKeys.v26763, maskMove6), (EN.Certificate.SharedKeys.v26201, maskMove7), (EN.Certificate.SharedKeys.v26895, maskMove8), (EN.Certificate.SharedKeys.v26021, maskMove9), (EN.Certificate.SharedKeys.v26763, maskMove10), (EN.Certificate.SharedKeys.v26201, maskMove11), (EN.Certificate.SharedKeys.v26895, maskMove12), (EN.Certificate.SharedKeys.v30320, maskMove13), (EN.Certificate.SharedKeys.v30772, maskMove14), (EN.Certificate.SharedKeys.v30363, maskMove15), (EN.Certificate.SharedKeys.v30824, maskMove16), (EN.Certificate.SharedKeys.v31306, maskMove17), (EN.Certificate.SharedKeys.v31338, maskMove18), (EN.Certificate.SharedKeys.v31346, maskMove19), (EN.Certificate.SharedKeys.v31372, maskMove20), (EN.Certificate.SharedKeys.v31403, maskMove21), (EN.Certificate.SharedKeys.v31458, maskMove22), (EN.Certificate.SharedKeys.v31470, maskMove23), (EN.Certificate.SharedKeys.v31512, maskMove24), (EN.Certificate.SharedKeys.v31403, maskMove25), (EN.Certificate.SharedKeys.v31458, maskMove26), (EN.Certificate.SharedKeys.v31470, maskMove27), (EN.Certificate.SharedKeys.v31512, maskMove28), (EN.Certificate.SharedKeys.v31537, maskMove29), (EN.Certificate.SharedKeys.v31581, maskMove30), (EN.Certificate.SharedKeys.v31589, maskMove31), (EN.Certificate.SharedKeys.v31623, maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex5 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨758, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-2671047) 67108864, #[(⟨6, 758, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7150, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39662, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39918, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43894, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44014, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48045, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 41964, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44012, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48108, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48567, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48573, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05873, maskMove96), (EN.Certificate.SharedKeys.v16476, maskMove65), (EN.Certificate.SharedKeys.v17251, maskMove66), (EN.Certificate.SharedKeys.v18539, maskMove67), (EN.Certificate.SharedKeys.v19351, maskMove68), (EN.Certificate.SharedKeys.v18539, maskMove69), (EN.Certificate.SharedKeys.v19351, maskMove70), (EN.Certificate.SharedKeys.v22596, maskMove71), (EN.Certificate.SharedKeys.v23178, maskMove72), (EN.Certificate.SharedKeys.v22342, maskMove73), (EN.Certificate.SharedKeys.v24345, maskMove74), (EN.Certificate.SharedKeys.v26190, maskMove75), (EN.Certificate.SharedKeys.v26873, maskMove76), (EN.Certificate.SharedKeys.v26190, maskMove77), (EN.Certificate.SharedKeys.v26873, maskMove78), (EN.Certificate.SharedKeys.v30346, maskMove79), (EN.Certificate.SharedKeys.v30801, maskMove80), (EN.Certificate.SharedKeys.v24277, maskMove2), (EN.Certificate.SharedKeys.v24345, maskMove4), (EN.Certificate.SharedKeys.v26741, maskMove6), (EN.Certificate.SharedKeys.v26873, maskMove8), (EN.Certificate.SharedKeys.v26741, maskMove10), (EN.Certificate.SharedKeys.v26873, maskMove12), (EN.Certificate.SharedKeys.v30759, maskMove14), (EN.Certificate.SharedKeys.v30801, maskMove16), (EN.Certificate.SharedKeys.v31340, maskMove18), (EN.Certificate.SharedKeys.v31373, maskMove20), (EN.Certificate.SharedKeys.v31461, maskMove22), (EN.Certificate.SharedKeys.v31513, maskMove24), (EN.Certificate.SharedKeys.v31461, maskMove26), (EN.Certificate.SharedKeys.v31513, maskMove28), (EN.Certificate.SharedKeys.v31583, maskMove30), (EN.Certificate.SharedKeys.v31624, maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨758, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-2671047) 67108864, #[(⟨6, 758, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2550, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3054, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7150, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39662, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39918, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41964, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41966, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44012, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44014, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48108, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48109, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39548, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48045, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48567, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48573, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48575, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05873, maskMove96), (EN.Certificate.SharedKeys.v16476, maskMove65), (EN.Certificate.SharedKeys.v17251, maskMove66), (EN.Certificate.SharedKeys.v18539, maskMove67), (EN.Certificate.SharedKeys.v19351, maskMove68), (EN.Certificate.SharedKeys.v18539, maskMove69), (EN.Certificate.SharedKeys.v19351, maskMove70), (EN.Certificate.SharedKeys.v22596, maskMove71), (EN.Certificate.SharedKeys.v23178, maskMove72), (EN.Certificate.SharedKeys.v22342, maskMove73), (EN.Certificate.SharedKeys.v24345, maskMove74), (EN.Certificate.SharedKeys.v26190, maskMove75), (EN.Certificate.SharedKeys.v26873, maskMove76), (EN.Certificate.SharedKeys.v26190, maskMove77), (EN.Certificate.SharedKeys.v26873, maskMove78), (EN.Certificate.SharedKeys.v30346, maskMove79), (EN.Certificate.SharedKeys.v30801, maskMove80), (EN.Certificate.SharedKeys.v24277, maskMove2), (EN.Certificate.SharedKeys.v24345, maskMove4), (EN.Certificate.SharedKeys.v26741, maskMove6), (EN.Certificate.SharedKeys.v26873, maskMove8), (EN.Certificate.SharedKeys.v26741, maskMove10), (EN.Certificate.SharedKeys.v26873, maskMove12), (EN.Certificate.SharedKeys.v30759, maskMove14), (EN.Certificate.SharedKeys.v30801, maskMove16), (EN.Certificate.SharedKeys.v31340, maskMove18), (EN.Certificate.SharedKeys.v31373, maskMove20), (EN.Certificate.SharedKeys.v31461, maskMove22), (EN.Certificate.SharedKeys.v31513, maskMove24), (EN.Certificate.SharedKeys.v31461, maskMove26), (EN.Certificate.SharedKeys.v31513, maskMove28), (EN.Certificate.SharedKeys.v31583, maskMove30), (EN.Certificate.SharedKeys.v31624, maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨758, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-4221325) 67108864, #[(⟨6, 758, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6823, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7150, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39654, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39918, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43894, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44012, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44014, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48044, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48045, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48108, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48109, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48564, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48567, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48575, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v05872, maskMove97), (EN.Certificate.SharedKeys.v17962, maskMove90), (EN.Certificate.SharedKeys.v18539, maskMove67), (EN.Certificate.SharedKeys.v18539, maskMove82), (EN.Certificate.SharedKeys.v19351, maskMove68), (EN.Certificate.SharedKeys.v22493, maskMove91), (EN.Certificate.SharedKeys.v22596, maskMove71), (EN.Certificate.SharedKeys.v22596, maskMove84), (EN.Certificate.SharedKeys.v23178, maskMove72), (EN.Certificate.SharedKeys.v26003, maskMove92), (EN.Certificate.SharedKeys.v26190, maskMove75), (EN.Certificate.SharedKeys.v26741, maskMove86), (EN.Certificate.SharedKeys.v26873, maskMove76), (EN.Certificate.SharedKeys.v30311, maskMove93), (EN.Certificate.SharedKeys.v30346, maskMove79), (EN.Certificate.SharedKeys.v30759, maskMove88), (EN.Certificate.SharedKeys.v30801, maskMove80), (EN.Certificate.SharedKeys.v26003, maskMove5), (EN.Certificate.SharedKeys.v26741, maskMove6), (EN.Certificate.SharedKeys.v26190, maskMove7), (EN.Certificate.SharedKeys.v26873, maskMove8), (EN.Certificate.SharedKeys.v30311, maskMove13), (EN.Certificate.SharedKeys.v30759, maskMove14), (EN.Certificate.SharedKeys.v30346, maskMove15), (EN.Certificate.SharedKeys.v30801, maskMove16), (EN.Certificate.SharedKeys.v31404, maskMove21), (EN.Certificate.SharedKeys.v31461, maskMove22), (EN.Certificate.SharedKeys.v31461, maskMove23), (EN.Certificate.SharedKeys.v31513, maskMove24), (EN.Certificate.SharedKeys.v31538, maskMove29), (EN.Certificate.SharedKeys.v31583, maskMove30), (EN.Certificate.SharedKeys.v31583, maskMove31), (EN.Certificate.SharedKeys.v31624, maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758.vertex2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-4221325) 67108864, #[(⟨6, 758, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 758, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6823, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6894, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7150, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39654, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39662, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39918, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43889, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43894, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44012, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44014, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48044, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48045, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48108, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48109, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48564, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48567, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48572, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48573, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48575, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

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

end EN.Certificate.ReplayDegreeRows.Rows06384
end
