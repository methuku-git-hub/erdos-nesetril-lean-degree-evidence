module
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayMaskMoves
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCompact.Counts3Part000
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P001
public import ENReplay.Keys.P002
public import ENReplay.Keys.P003
public import ENReplay.Keys.P004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
public import ENReplay.Keys.P010
public import ENReplay.Keys.P011
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P014
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P022
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P029
public import ENReplay.Keys.P031
public import ENReplay.Keys.P037
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part017
public import ENReplay.Keys.P015
public import ENReplay.Keys.P020
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P030
public import ENReplay.Keys.P041

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows03456

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 3
  source := 185
  destination := 185
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 4
  source := 873
  destination := 663
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 889
  destination := 761
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 4
  source := 2921
  destination := 923
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 4
  source := 2937
  destination := 1781
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 4
  source := 9065
  destination := 923
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 9081
  destination := 1781
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 4
  source := 11113
  destination := 5873
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 4
  source := 11129
  destination := 5875
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 4
  source := 17257
  destination := 926
  witness := ⟨#[5, 0, 2, 3, 1, 4], #[1, 4, 2, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 17273
  destination := 5911
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 19305
  destination := 1885
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 19321
  destination := 5943
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 4
  source := 25449
  destination := 1885
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 25465
  destination := 5943
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 4
  source := 27497
  destination := 5950
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 27513
  destination := 5951
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 4
  source := 2665
  destination := 694
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 2681
  destination := 762
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 10857
  destination := 1780
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 10873
  destination := 1788
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 19049
  destination := 1881
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 19065
  destination := 5941
  witness := ⟨#[2, 1, 0, 5, 4, 3], #[2, 1, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 27241
  destination := 5948
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 27257
  destination := 5949
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 8809
  destination := 694
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 8825
  destination := 762
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 25193
  destination := 1881
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 25209
  destination := 5941
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 17001
  destination := 760
  witness := ⟨#[4, 1, 2, 3, 0, 5], #[4, 1, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 17017
  destination := 5907
  witness := ⟨#[2, 0, 1, 5, 3, 4], #[1, 2, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 4
  source := 633
  destination := 633
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 2297
  destination := 2297
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 3321
  destination := 2553
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 18681
  destination := 2554
  witness := ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 19705
  destination := 6645
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 133369
  destination := 2554
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 134393
  destination := 6645
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 149753
  destination := 6652
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 150777
  destination := 39411
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 526585
  destination := 39475
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 527609
  destination := 39539
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 542969
  destination := 39541
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 543993
  destination := 39667
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 657657
  destination := 39541
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 658681
  destination := 39667
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 674041
  destination := 39673
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 675065
  destination := 39923
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1050873
  destination := 39475
  witness := ⟨#[0, 2, 3, 4, 6, 1, 5], #[0, 5, 1, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1051897
  destination := 39539
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1067257
  destination := 39541
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1068281
  destination := 39667
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1181945
  destination := 39541
  witness := ⟨#[0, 3, 4, 2, 6, 5, 1], #[0, 6, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1182969
  destination := 39667
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1198329
  destination := 39673
  witness := ⟨#[0, 4, 2, 3, 6, 5, 1], #[0, 6, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1199353
  destination := 39923
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1575161
  destination := 40499
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1576185
  destination := 40563
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1591545
  destination := 40565
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1592569
  destination := 40567
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1706233
  destination := 40565
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1707257
  destination := 40567
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1722617
  destination := 40573
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1723641
  destination := 40575
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 3289
  destination := 2545
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 19673
  destination := 6641
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 134361
  destination := 6641
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 150745
  destination := 39409
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 527577
  destination := 39538
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 543961
  destination := 39666
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 658649
  destination := 39666
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 675033
  destination := 39922
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1051865
  destination := 39538
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1068249
  destination := 39666
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1182937
  destination := 39666
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1199321
  destination := 39922
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1576153
  destination := 40562
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1592537
  destination := 40566
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1707225
  destination := 40566
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1723609
  destination := 40574
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 18649
  destination := 2546
  witness := ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 149721
  destination := 6644
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 542937
  destination := 39540
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 674009
  destination := 39672
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 1067225
  destination := 39540
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1198297
  destination := 39672
  witness := ⟨#[0, 4, 2, 3, 6, 5, 1], #[0, 6, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 1591513
  destination := 40564
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1722585
  destination := 40572
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 133337
  destination := 2546
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 657625
  destination := 39540
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 1181913
  destination := 39540
  witness := ⟨#[0, 3, 4, 2, 6, 5, 1], #[0, 6, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 1706201
  destination := 40564
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 633
  destination := 633
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 526553
  destination := 39459
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 1575129
  destination := 40498
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 1
  source := 7
  destination := 7
  witness := ⟨#[0, 1, 2], #[0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 2
  source := 43
  destination := 15
  witness := ⟨#[1, 2, 0, 3], #[2, 0, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 2
  source := 47
  destination := 31
  witness := ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 2
  source := 59
  destination := 31
  witness := ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 1
  source := 7
  destination := 7
  witness := ⟨#[1, 0, 2], #[1, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 3, 2], #[0, 1, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 3
  source := 535
  destination := 185
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 3
  source := 543
  destination := 207
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 3
  source := 599
  destination := 221
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 3
  source := 607
  destination := 223
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 3
  source := 791
  destination := 221
  witness := ⟨#[1, 4, 0, 2, 3], #[2, 0, 3, 4, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 3
  source := 799
  destination := 223
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 3
  source := 855
  destination := 254
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 3
  source := 863
  destination := 255
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 3
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 3
  source := 95
  destination := 63
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 3
  source := 287
  destination := 63
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 3
  source := 351
  destination := 191
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove115 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove116 : CheckedMaskMove where
  level := 3
  source := 87
  destination := 59
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove117 : CheckedMaskMove where
  level := 3
  source := 343
  destination := 187
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨185, (1, 2), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-551099) 67108864, #[(⟨5, 185, 4, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 4, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 663, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 7, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 6, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5911, 0, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 0, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 0, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 4, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 2, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 9, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02010, maskMove0), (EN.Certificate.SharedKeys.v04814, maskMove1), (EN.Certificate.SharedKeys.v06188, maskMove2), (EN.Certificate.SharedKeys.v07120, maskMove3), (EN.Certificate.SharedKeys.v08837, maskMove4), (EN.Certificate.SharedKeys.v07172, maskMove5), (EN.Certificate.SharedKeys.v08886, maskMove6), (EN.Certificate.SharedKeys.v12000, maskMove7), (EN.Certificate.SharedKeys.v12131, maskMove8), (EN.Certificate.SharedKeys.v07241, maskMove9), (EN.Certificate.SharedKeys.v12356, maskMove10), (EN.Certificate.SharedKeys.v09836, maskMove11), (EN.Certificate.SharedKeys.v12624, maskMove12), (EN.Certificate.SharedKeys.v09962, maskMove13), (EN.Certificate.SharedKeys.v12720, maskMove14), (EN.Certificate.SharedKeys.v13099, maskMove15), (EN.Certificate.SharedKeys.v13381, maskMove16)]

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
  replayPatternAt 3 ⟨185, (1, 2), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-2213671) 67108864, #[(⟨5, 185, 4, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 4, 7, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 694, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 6, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5941, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 0, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5948, 2, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 9, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 9, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02009, maskMove0), (EN.Certificate.SharedKeys.v05078, maskMove17), (EN.Certificate.SharedKeys.v06346, maskMove18), (EN.Certificate.SharedKeys.v07120, maskMove3), (EN.Certificate.SharedKeys.v08837, maskMove4), (EN.Certificate.SharedKeys.v08608, maskMove19), (EN.Certificate.SharedKeys.v09153, maskMove20), (EN.Certificate.SharedKeys.v12000, maskMove7), (EN.Certificate.SharedKeys.v12131, maskMove8), (EN.Certificate.SharedKeys.v09523, maskMove21), (EN.Certificate.SharedKeys.v12532, maskMove22), (EN.Certificate.SharedKeys.v09836, maskMove11), (EN.Certificate.SharedKeys.v12624, maskMove12), (EN.Certificate.SharedKeys.v12790, maskMove23), (EN.Certificate.SharedKeys.v13022, maskMove24), (EN.Certificate.SharedKeys.v13099, maskMove15), (EN.Certificate.SharedKeys.v13381, maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowMaskMovesOK pattern1 sizeOK1 2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨185, (1, 2), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-10919) 67108864, #[(⟨5, 185, 4, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 4, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 2, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 7, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 6, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 4, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 4, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5948, 2, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 9, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 9, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02008, maskMove0), (EN.Certificate.SharedKeys.v05141, maskMove25), (EN.Certificate.SharedKeys.v06381, maskMove26), (EN.Certificate.SharedKeys.v07172, maskMove5), (EN.Certificate.SharedKeys.v08886, maskMove6), (EN.Certificate.SharedKeys.v08608, maskMove19), (EN.Certificate.SharedKeys.v09153, maskMove20), (EN.Certificate.SharedKeys.v12000, maskMove7), (EN.Certificate.SharedKeys.v12131, maskMove8), (EN.Certificate.SharedKeys.v09583, maskMove27), (EN.Certificate.SharedKeys.v12576, maskMove28), (EN.Certificate.SharedKeys.v09962, maskMove13), (EN.Certificate.SharedKeys.v12720, maskMove14), (EN.Certificate.SharedKeys.v12790, maskMove23), (EN.Certificate.SharedKeys.v13022, maskMove24), (EN.Certificate.SharedKeys.v13099, maskMove15), (EN.Certificate.SharedKeys.v13381, maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowMaskMovesOK pattern2 sizeOK2 3 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨185, (1, 2), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-332179) 16777216, #[(⟨5, 185, 4, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 4, 7, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 760, 5, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5907, 0, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5911, 0, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5941, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 0, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 4, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 4, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5948, 2, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 9, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 9, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02007, maskMove0), (EN.Certificate.SharedKeys.v06046, maskMove29), (EN.Certificate.SharedKeys.v12306, maskMove30), (EN.Certificate.SharedKeys.v07241, maskMove9), (EN.Certificate.SharedKeys.v12356, maskMove10), (EN.Certificate.SharedKeys.v09523, maskMove21), (EN.Certificate.SharedKeys.v12532, maskMove22), (EN.Certificate.SharedKeys.v09836, maskMove11), (EN.Certificate.SharedKeys.v12624, maskMove12), (EN.Certificate.SharedKeys.v09583, maskMove27), (EN.Certificate.SharedKeys.v12576, maskMove28), (EN.Certificate.SharedKeys.v09962, maskMove13), (EN.Certificate.SharedKeys.v12720, maskMove14), (EN.Certificate.SharedKeys.v12790, maskMove23), (EN.Certificate.SharedKeys.v13022, maskMove24), (EN.Certificate.SharedKeys.v13099, maskMove15), (EN.Certificate.SharedKeys.v13381, maskMove16)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowMaskMovesOK pattern3 sizeOK3 4 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨633, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-831081) 67108864, #[(⟨6, 633, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2297, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39539, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39541, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39667, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39541, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39667, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39673, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39923, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40499, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04554, maskMove31), (EN.Certificate.SharedKeys.v16150, maskMove32), (EN.Certificate.SharedKeys.v16546, maskMove33), (EN.Certificate.SharedKeys.v16570, maskMove34), (EN.Certificate.SharedKeys.v17812, maskMove35), (EN.Certificate.SharedKeys.v16575, maskMove36), (EN.Certificate.SharedKeys.v17819, maskMove37), (EN.Certificate.SharedKeys.v17862, maskMove38), (EN.Certificate.SharedKeys.v21591, maskMove39), (EN.Certificate.SharedKeys.v21706, maskMove40), (EN.Certificate.SharedKeys.v22143, maskMove41), (EN.Certificate.SharedKeys.v22221, maskMove42), (EN.Certificate.SharedKeys.v22805, maskMove43), (EN.Certificate.SharedKeys.v22224, maskMove44), (EN.Certificate.SharedKeys.v22807, maskMove45), (EN.Certificate.SharedKeys.v22952, maskMove46), (EN.Certificate.SharedKeys.v23326, maskMove47), (EN.Certificate.SharedKeys.v21706, maskMove48), (EN.Certificate.SharedKeys.v22143, maskMove49), (EN.Certificate.SharedKeys.v22221, maskMove50), (EN.Certificate.SharedKeys.v22805, maskMove51), (EN.Certificate.SharedKeys.v22224, maskMove52), (EN.Certificate.SharedKeys.v22807, maskMove53), (EN.Certificate.SharedKeys.v22952, maskMove54), (EN.Certificate.SharedKeys.v23326, maskMove55), (EN.Certificate.SharedKeys.v23524, maskMove56), (EN.Certificate.SharedKeys.v23646, maskMove57), (EN.Certificate.SharedKeys.v23686, maskMove58), (EN.Certificate.SharedKeys.v23772, maskMove59), (EN.Certificate.SharedKeys.v23688, maskMove60), (EN.Certificate.SharedKeys.v23774, maskMove61), (EN.Certificate.SharedKeys.v23835, maskMove62), (EN.Certificate.SharedKeys.v23911, maskMove63)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowMaskMovesOK pattern4 sizeOK4 0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨633, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (269243) 67108864, #[(⟨6, 633, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39409, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39539, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39666, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39667, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39666, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39667, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39922, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39923, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40562, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04553, maskMove31), (EN.Certificate.SharedKeys.v16411, maskMove64), (EN.Certificate.SharedKeys.v16546, maskMove33), (EN.Certificate.SharedKeys.v17744, maskMove65), (EN.Certificate.SharedKeys.v17812, maskMove35), (EN.Certificate.SharedKeys.v17747, maskMove66), (EN.Certificate.SharedKeys.v17819, maskMove37), (EN.Certificate.SharedKeys.v21568, maskMove67), (EN.Certificate.SharedKeys.v21591, maskMove39), (EN.Certificate.SharedKeys.v22106, maskMove68), (EN.Certificate.SharedKeys.v22143, maskMove41), (EN.Certificate.SharedKeys.v22750, maskMove69), (EN.Certificate.SharedKeys.v22805, maskMove43), (EN.Certificate.SharedKeys.v22752, maskMove70), (EN.Certificate.SharedKeys.v22807, maskMove45), (EN.Certificate.SharedKeys.v23278, maskMove71), (EN.Certificate.SharedKeys.v23326, maskMove47), (EN.Certificate.SharedKeys.v22106, maskMove72), (EN.Certificate.SharedKeys.v22143, maskMove49), (EN.Certificate.SharedKeys.v22750, maskMove73), (EN.Certificate.SharedKeys.v22805, maskMove51), (EN.Certificate.SharedKeys.v22752, maskMove74), (EN.Certificate.SharedKeys.v22807, maskMove53), (EN.Certificate.SharedKeys.v23278, maskMove75), (EN.Certificate.SharedKeys.v23326, maskMove55), (EN.Certificate.SharedKeys.v23625, maskMove76), (EN.Certificate.SharedKeys.v23646, maskMove57), (EN.Certificate.SharedKeys.v23724, maskMove77), (EN.Certificate.SharedKeys.v23772, maskMove59), (EN.Certificate.SharedKeys.v23726, maskMove78), (EN.Certificate.SharedKeys.v23774, maskMove61), (EN.Certificate.SharedKeys.v23869, maskMove79), (EN.Certificate.SharedKeys.v23911, maskMove63)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowMaskMovesOK pattern5 sizeOK5 1 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨633, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (2689) 8388608, #[(⟨6, 633, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2546, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39409, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39541, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39666, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39667, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39672, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39673, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39922, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39923, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40564, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04552, maskMove31), (EN.Certificate.SharedKeys.v16428, maskMove80), (EN.Certificate.SharedKeys.v16570, maskMove34), (EN.Certificate.SharedKeys.v17744, maskMove65), (EN.Certificate.SharedKeys.v17812, maskMove35), (EN.Certificate.SharedKeys.v17778, maskMove81), (EN.Certificate.SharedKeys.v17862, maskMove38), (EN.Certificate.SharedKeys.v21568, maskMove67), (EN.Certificate.SharedKeys.v21591, maskMove39), (EN.Certificate.SharedKeys.v22176, maskMove82), (EN.Certificate.SharedKeys.v22221, maskMove42), (EN.Certificate.SharedKeys.v22750, maskMove69), (EN.Certificate.SharedKeys.v22805, maskMove43), (EN.Certificate.SharedKeys.v22913, maskMove83), (EN.Certificate.SharedKeys.v22952, maskMove46), (EN.Certificate.SharedKeys.v23278, maskMove71), (EN.Certificate.SharedKeys.v23326, maskMove47), (EN.Certificate.SharedKeys.v22176, maskMove84), (EN.Certificate.SharedKeys.v22221, maskMove50), (EN.Certificate.SharedKeys.v22750, maskMove73), (EN.Certificate.SharedKeys.v22805, maskMove51), (EN.Certificate.SharedKeys.v22913, maskMove85), (EN.Certificate.SharedKeys.v22952, maskMove54), (EN.Certificate.SharedKeys.v23278, maskMove75), (EN.Certificate.SharedKeys.v23326, maskMove55), (EN.Certificate.SharedKeys.v23663, maskMove86), (EN.Certificate.SharedKeys.v23686, maskMove58), (EN.Certificate.SharedKeys.v23724, maskMove77), (EN.Certificate.SharedKeys.v23772, maskMove59), (EN.Certificate.SharedKeys.v23801, maskMove87), (EN.Certificate.SharedKeys.v23835, maskMove62), (EN.Certificate.SharedKeys.v23869, maskMove79), (EN.Certificate.SharedKeys.v23911, maskMove63)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowMaskMovesOK pattern6 sizeOK6 2 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨633, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (150183) 8388608, #[(⟨6, 633, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2546, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39409, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39541, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39666, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39667, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39672, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39673, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39922, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39923, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40564, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04551, maskMove31), (EN.Certificate.SharedKeys.v16433, maskMove88), (EN.Certificate.SharedKeys.v16575, maskMove36), (EN.Certificate.SharedKeys.v17747, maskMove66), (EN.Certificate.SharedKeys.v17819, maskMove37), (EN.Certificate.SharedKeys.v17778, maskMove81), (EN.Certificate.SharedKeys.v17862, maskMove38), (EN.Certificate.SharedKeys.v21568, maskMove67), (EN.Certificate.SharedKeys.v21591, maskMove39), (EN.Certificate.SharedKeys.v22179, maskMove89), (EN.Certificate.SharedKeys.v22224, maskMove44), (EN.Certificate.SharedKeys.v22752, maskMove70), (EN.Certificate.SharedKeys.v22807, maskMove45), (EN.Certificate.SharedKeys.v22913, maskMove83), (EN.Certificate.SharedKeys.v22952, maskMove46), (EN.Certificate.SharedKeys.v23278, maskMove71), (EN.Certificate.SharedKeys.v23326, maskMove47), (EN.Certificate.SharedKeys.v22179, maskMove90), (EN.Certificate.SharedKeys.v22224, maskMove52), (EN.Certificate.SharedKeys.v22752, maskMove74), (EN.Certificate.SharedKeys.v22807, maskMove53), (EN.Certificate.SharedKeys.v22913, maskMove85), (EN.Certificate.SharedKeys.v22952, maskMove54), (EN.Certificate.SharedKeys.v23278, maskMove75), (EN.Certificate.SharedKeys.v23326, maskMove55), (EN.Certificate.SharedKeys.v23665, maskMove91), (EN.Certificate.SharedKeys.v23688, maskMove60), (EN.Certificate.SharedKeys.v23726, maskMove78), (EN.Certificate.SharedKeys.v23774, maskMove61), (EN.Certificate.SharedKeys.v23801, maskMove87), (EN.Certificate.SharedKeys.v23835, maskMove62), (EN.Certificate.SharedKeys.v23869, maskMove79), (EN.Certificate.SharedKeys.v23911, maskMove63)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowMaskMovesOK pattern7 sizeOK7 3 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨633, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-391825) 67108864, #[(⟨6, 633, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39459, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40562, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04550, maskMove92), (EN.Certificate.SharedKeys.v21641, maskMove93), (EN.Certificate.SharedKeys.v21706, maskMove40), (EN.Certificate.SharedKeys.v22106, maskMove68), (EN.Certificate.SharedKeys.v22143, maskMove41), (EN.Certificate.SharedKeys.v22176, maskMove82), (EN.Certificate.SharedKeys.v22221, maskMove42), (EN.Certificate.SharedKeys.v22750, maskMove69), (EN.Certificate.SharedKeys.v22805, maskMove43), (EN.Certificate.SharedKeys.v22179, maskMove89), (EN.Certificate.SharedKeys.v22224, maskMove44), (EN.Certificate.SharedKeys.v22752, maskMove70), (EN.Certificate.SharedKeys.v22807, maskMove45), (EN.Certificate.SharedKeys.v22913, maskMove83), (EN.Certificate.SharedKeys.v22952, maskMove46), (EN.Certificate.SharedKeys.v23278, maskMove71), (EN.Certificate.SharedKeys.v23326, maskMove47), (EN.Certificate.SharedKeys.v23499, maskMove94), (EN.Certificate.SharedKeys.v23524, maskMove56), (EN.Certificate.SharedKeys.v23625, maskMove76), (EN.Certificate.SharedKeys.v23646, maskMove57), (EN.Certificate.SharedKeys.v23663, maskMove86), (EN.Certificate.SharedKeys.v23686, maskMove58), (EN.Certificate.SharedKeys.v23724, maskMove77), (EN.Certificate.SharedKeys.v23772, maskMove59), (EN.Certificate.SharedKeys.v23665, maskMove91), (EN.Certificate.SharedKeys.v23688, maskMove60), (EN.Certificate.SharedKeys.v23726, maskMove78), (EN.Certificate.SharedKeys.v23774, maskMove61), (EN.Certificate.SharedKeys.v23801, maskMove87), (EN.Certificate.SharedKeys.v23835, maskMove62), (EN.Certificate.SharedKeys.v23869, maskMove79), (EN.Certificate.SharedKeys.v23911, maskMove63)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowMaskMovesOK pattern8 sizeOK8 4 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-391825) 67108864, #[(⟨6, 633, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39459, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40562, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 1), #[0, 0, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-827149) 8388608, #[(⟨3, 7, 0, 0, #[0, 0, 1]⟩, 1), (⟨3, 7, 0, 0, #[0, 0, 2]⟩, -1), (⟨4, 15, 3, 3, #[1, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 1, 0, 0]⟩, -2), (⟨4, 63, 0, 0, #[0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00071, maskMove95), (EN.Certificate.SharedKeys.v00459, maskMove96), (EN.Certificate.SharedKeys.v00585, maskMove97), (EN.Certificate.SharedKeys.v00585, maskMove98), (EN.Certificate.SharedKeys.v00678, maskMove99)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowMaskMovesOK pattern10 sizeOK10 2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 1), #[0, 0, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-136007) 33554432, #[(⟨3, 7, 0, 0, #[0, 0, 1]⟩, 1), (⟨3, 7, 0, 0, #[0, 1, 1]⟩, -1), (⟨4, 15, 0, 0, #[0, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 1, 0, 0]⟩, -1), (⟨4, 31, 0, 0, #[0, 0, 0, 1]⟩, -1), (⟨4, 63, 0, 0, #[0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00075, maskMove100), (EN.Certificate.SharedKeys.v00273, maskMove101), (EN.Certificate.SharedKeys.v00525, maskMove102), (EN.Certificate.SharedKeys.v00585, maskMove97), (EN.Certificate.SharedKeys.v00678, maskMove99)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowMaskMovesOK pattern11 sizeOK11 0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-136007) 33554432, #[(⟨3, 7, 0, 0, #[0, 0, 1]⟩, 1), (⟨3, 7, 0, 0, #[0, 1, 1]⟩, -1), (⟨4, 15, 0, 0, #[0, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 1, 0, 0]⟩, -1), (⟨4, 31, 0, 0, #[0, 0, 0, 1]⟩, -1), (⟨4, 63, 0, 0, #[0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  replayPatternAt 2 ⟨15, (1, 2), (1, 2), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-1041505) 33554432, #[(⟨4, 15, 3, 3, #[0, 0, 0, 2]⟩, 1), (⟨4, 15, 3, 3, #[0, 0, 0, 3]⟩, -1), (⟨5, 185, 7, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 6, 6, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 2, 0, 0]⟩, -2), (⟨5, 223, 6, 6, #[0, 0, 0, 2, 0]⟩, -2), (⟨5, 254, 7, 7, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 7, 7, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00449, maskMove101), (EN.Certificate.SharedKeys.v02027, maskMove103), (EN.Certificate.SharedKeys.v02498, maskMove104), (EN.Certificate.SharedKeys.v02726, maskMove105), (EN.Certificate.SharedKeys.v03060, maskMove106), (EN.Certificate.SharedKeys.v02726, maskMove107), (EN.Certificate.SharedKeys.v03060, maskMove108), (EN.Certificate.SharedKeys.v03264, maskMove109), (EN.Certificate.SharedKeys.v03510, maskMove110)]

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
  replayPatternAt 2 ⟨15, (1, 2), (1, 2), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-50125) 4194304, #[(⟨4, 15, 3, 3, #[0, 0, 0, 2]⟩, 1), (⟨4, 15, 3, 3, #[1, 0, 0, 2]⟩, -1), (⟨5, 31, 4, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 207, 6, 6, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 63, 4, 4, #[0, 0, 0, 0, 2]⟩, -2), (⟨5, 223, 6, 6, #[0, 0, 0, 2, 0]⟩, -2), (⟨5, 191, 4, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 7, 7, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00461, maskMove101), (EN.Certificate.SharedKeys.v00987, maskMove111), (EN.Certificate.SharedKeys.v01659, maskMove112), (EN.Certificate.SharedKeys.v01659, maskMove113), (EN.Certificate.SharedKeys.v02390, maskMove114), (EN.Certificate.SharedKeys.v02498, maskMove104), (EN.Certificate.SharedKeys.v03060, maskMove106), (EN.Certificate.SharedKeys.v03060, maskMove108), (EN.Certificate.SharedKeys.v03510, maskMove110)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowMaskMovesOK pattern14 sizeOK14 0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 2 ⟨15, (1, 2), (1, 2), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-128823) 16777216, #[(⟨4, 15, 3, 3, #[0, 0, 0, 2]⟩, 1), (⟨4, 15, 3, 3, #[0, 0, 1, 2]⟩, -1), (⟨5, 59, 1, 1, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 63, 4, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 187, 4, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 254, 7, 7, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 191, 4, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 7, 7, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00452, maskMove115), (EN.Certificate.SharedKeys.v01167, maskMove116), (EN.Certificate.SharedKeys.v01659, maskMove112), (EN.Certificate.SharedKeys.v02204, maskMove117), (EN.Certificate.SharedKeys.v02390, maskMove114), (EN.Certificate.SharedKeys.v02726, maskMove105), (EN.Certificate.SharedKeys.v03060, maskMove106), (EN.Certificate.SharedKeys.v03264, maskMove109), (EN.Certificate.SharedKeys.v03510, maskMove110)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowMaskMovesOK pattern15 sizeOK15 1 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 1 row15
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

end EN.Certificate.ReplayDegreeRows.Rows03456
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03472

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 3
  source := 87
  destination := 59
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 3
  source := 95
  destination := 63
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 3
  source := 343
  destination := 187
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 3
  source := 351
  destination := 191
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 3
  source := 599
  destination := 221
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 3
  source := 607
  destination := 223
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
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
  source := 185
  destination := 185
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 633
  destination := 633
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 889
  destination := 761
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 2681
  destination := 762
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 4
  source := 2937
  destination := 1781
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 8825
  destination := 762
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 4
  source := 9081
  destination := 1781
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 10873
  destination := 1788
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 4
  source := 11129
  destination := 5875
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 17017
  destination := 5907
  witness := ⟨#[2, 0, 1, 5, 3, 4], #[1, 2, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 17273
  destination := 5911
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 19065
  destination := 5941
  witness := ⟨#[2, 1, 0, 5, 4, 3], #[2, 1, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 19321
  destination := 5943
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 25209
  destination := 5941
  witness := ⟨#[2, 1, 5, 0, 4, 3], #[3, 1, 0, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 25465
  destination := 5943
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 27257
  destination := 5949
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 27513
  destination := 5951
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 873
  destination := 663
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 2921
  destination := 923
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 9065
  destination := 923
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 11113
  destination := 5873
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 17257
  destination := 926
  witness := ⟨#[5, 0, 2, 3, 1, 4], #[1, 4, 2, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 4
  source := 19305
  destination := 1885
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 4
  source := 25449
  destination := 1885
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 4
  source := 27497
  destination := 5950
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 3
  source := 185
  destination := 185
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 4
  source := 2665
  destination := 694
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 4
  source := 10857
  destination := 1780
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 4
  source := 19049
  destination := 1881
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 4
  source := 27241
  destination := 5948
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 4
  source := 17001
  destination := 760
  witness := ⟨#[4, 1, 2, 3, 0, 5], #[4, 1, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 4
  source := 25193
  destination := 1881
  witness := ⟨#[3, 1, 5, 0, 2, 4], #[3, 1, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 2297
  destination := 2297
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 3321
  destination := 2553
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 18681
  destination := 2554
  witness := ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 19705
  destination := 6645
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 133369
  destination := 2554
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 134393
  destination := 6645
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 149753
  destination := 6652
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 150777
  destination := 39411
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 526585
  destination := 39475
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 527609
  destination := 39539
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 542969
  destination := 39541
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 543993
  destination := 39667
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 657657
  destination := 39541
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 658681
  destination := 39667
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 674041
  destination := 39673
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 675065
  destination := 39923
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1050873
  destination := 39475
  witness := ⟨#[0, 2, 3, 4, 6, 1, 5], #[0, 5, 1, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1051897
  destination := 39539
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1067257
  destination := 39541
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1068281
  destination := 39667
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1181945
  destination := 39541
  witness := ⟨#[0, 3, 4, 2, 6, 5, 1], #[0, 6, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1182969
  destination := 39667
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1198329
  destination := 39673
  witness := ⟨#[0, 4, 2, 3, 6, 5, 1], #[0, 6, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 1199353
  destination := 39923
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 1575161
  destination := 40499
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 1576185
  destination := 40563
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 1591545
  destination := 40565
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 1592569
  destination := 40567
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 1706233
  destination := 40565
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1707257
  destination := 40567
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1722617
  destination := 40573
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1723641
  destination := 40575
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 3289
  destination := 2545
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 19673
  destination := 6641
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 134361
  destination := 6641
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 150745
  destination := 39409
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 527577
  destination := 39538
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 543961
  destination := 39666
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 658649
  destination := 39666
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 675033
  destination := 39922
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 1051865
  destination := 39538
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 1068249
  destination := 39666
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 1182937
  destination := 39666
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 1199321
  destination := 39922
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1576153
  destination := 40562
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 1592537
  destination := 40566
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1707225
  destination := 40566
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1723609
  destination := 40574
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 633
  destination := 633
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 18649
  destination := 2546
  witness := ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 149721
  destination := 6644
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 542937
  destination := 39540
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 674009
  destination := 39672
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 1067225
  destination := 39540
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 1198297
  destination := 39672
  witness := ⟨#[0, 4, 2, 3, 6, 5, 1], #[0, 6, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 1591513
  destination := 40564
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 1722585
  destination := 40572
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 633
  destination := 633
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 526553
  destination := 39459
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 657625
  destination := 39540
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 5
  source := 1575129
  destination := 40498
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 5
  source := 1706201
  destination := 40564
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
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
  source := 375
  destination := 223
  witness := ⟨#[1, 0, 2, 4, 3], #[1, 0, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 3
  source := 383
  destination := 255
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 3
  source := 823
  destination := 254
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 3
  source := 831
  destination := 495
  witness := ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 3
  source := 887
  destination := 495
  witness := ⟨#[1, 0, 3, 4, 2], #[1, 0, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 3
  source := 895
  destination := 511
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 3
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 3
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 3
  source := 575
  destination := 223
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove115 : CheckedMaskMove where
  level := 3
  source := 639
  destination := 255
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove116 : CheckedMaskMove where
  level := 3
  source := 119
  destination := 63
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove117 : CheckedMaskMove where
  level := 3
  source := 631
  destination := 223
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove118 : CheckedMaskMove where
  level := 3
  source := 567
  destination := 187
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 2 ⟨15, (1, 2), (1, 2), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-128823) 16777216, #[(⟨4, 15, 3, 3, #[0, 0, 0, 2]⟩, 1), (⟨4, 15, 3, 3, #[0, 0, 1, 2]⟩, -1), (⟨5, 59, 1, 1, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 63, 4, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 187, 4, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 254, 7, 7, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 191, 4, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 7, 7, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00452, maskMove0), (EN.Certificate.SharedKeys.v01167, maskMove1), (EN.Certificate.SharedKeys.v01659, maskMove2), (EN.Certificate.SharedKeys.v02204, maskMove3), (EN.Certificate.SharedKeys.v02390, maskMove4), (EN.Certificate.SharedKeys.v02726, maskMove5), (EN.Certificate.SharedKeys.v03060, maskMove6), (EN.Certificate.SharedKeys.v03264, maskMove7), (EN.Certificate.SharedKeys.v03510, maskMove8)]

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
  replayPatternAt 3 ⟨185, (2, 3), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-2285033) 67108864, #[(⟨5, 185, 7, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 7, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1781, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1788, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 12, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5941, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 5943, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 5949, 12, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 12, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02027, maskMove9), (EN.Certificate.SharedKeys.v04559, maskMove10), (EN.Certificate.SharedKeys.v06206, maskMove11), (EN.Certificate.SharedKeys.v06367, maskMove12), (EN.Certificate.SharedKeys.v08907, maskMove13), (EN.Certificate.SharedKeys.v06367, maskMove14), (EN.Certificate.SharedKeys.v08907, maskMove15), (EN.Certificate.SharedKeys.v09146, maskMove16), (EN.Certificate.SharedKeys.v12136, maskMove17), (EN.Certificate.SharedKeys.v12330, maskMove18), (EN.Certificate.SharedKeys.v12410, maskMove19), (EN.Certificate.SharedKeys.v12570, maskMove20), (EN.Certificate.SharedKeys.v12738, maskMove21), (EN.Certificate.SharedKeys.v12570, maskMove22), (EN.Certificate.SharedKeys.v12738, maskMove23), (EN.Certificate.SharedKeys.v13028, maskMove24), (EN.Certificate.SharedKeys.v13387, maskMove25)]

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
  replayPatternAt 3 ⟨185, (2, 3), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-1037865) 67108864, #[(⟨5, 185, 7, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 7, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 663, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1781, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5873, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 12, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5911, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5943, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 5950, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 12, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02026, maskMove9), (EN.Certificate.SharedKeys.v04850, maskMove26), (EN.Certificate.SharedKeys.v06206, maskMove11), (EN.Certificate.SharedKeys.v07193, maskMove27), (EN.Certificate.SharedKeys.v08907, maskMove13), (EN.Certificate.SharedKeys.v07193, maskMove28), (EN.Certificate.SharedKeys.v08907, maskMove15), (EN.Certificate.SharedKeys.v12012, maskMove29), (EN.Certificate.SharedKeys.v12136, maskMove17), (EN.Certificate.SharedKeys.v07293, maskMove30), (EN.Certificate.SharedKeys.v12410, maskMove19), (EN.Certificate.SharedKeys.v10011, maskMove31), (EN.Certificate.SharedKeys.v12738, maskMove21), (EN.Certificate.SharedKeys.v10011, maskMove32), (EN.Certificate.SharedKeys.v12738, maskMove23), (EN.Certificate.SharedKeys.v13136, maskMove33), (EN.Certificate.SharedKeys.v13387, maskMove25)]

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
  replayPatternAt 3 ⟨185, (2, 3), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-478343) 33554432, #[(⟨5, 185, 7, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 7, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 12, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5941, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5948, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 12, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 12, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02025, maskMove34), (EN.Certificate.SharedKeys.v05113, maskMove35), (EN.Certificate.SharedKeys.v06367, maskMove12), (EN.Certificate.SharedKeys.v07193, maskMove27), (EN.Certificate.SharedKeys.v08907, maskMove13), (EN.Certificate.SharedKeys.v08601, maskMove36), (EN.Certificate.SharedKeys.v09146, maskMove16), (EN.Certificate.SharedKeys.v12012, maskMove29), (EN.Certificate.SharedKeys.v12136, maskMove17), (EN.Certificate.SharedKeys.v09577, maskMove37), (EN.Certificate.SharedKeys.v12570, maskMove20), (EN.Certificate.SharedKeys.v10011, maskMove31), (EN.Certificate.SharedKeys.v12738, maskMove21), (EN.Certificate.SharedKeys.v12827, maskMove38), (EN.Certificate.SharedKeys.v13028, maskMove24), (EN.Certificate.SharedKeys.v13136, maskMove33), (EN.Certificate.SharedKeys.v13387, maskMove25)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowMaskMovesOK pattern3 sizeOK3 2 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-478343) 33554432, #[(⟨5, 185, 7, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 7, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 12, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5941, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5948, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 12, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 12, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨185, (2, 3), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-146731) 16777216, #[(⟨5, 185, 7, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 7, 7, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 760, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5907, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 926, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5911, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 5941, 4, 4, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1885, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5943, 8, 8, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 5948, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 12, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 12, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02024, maskMove9), (EN.Certificate.SharedKeys.v06065, maskMove39), (EN.Certificate.SharedKeys.v12330, maskMove18), (EN.Certificate.SharedKeys.v07293, maskMove30), (EN.Certificate.SharedKeys.v12410, maskMove19), (EN.Certificate.SharedKeys.v09577, maskMove37), (EN.Certificate.SharedKeys.v12570, maskMove20), (EN.Certificate.SharedKeys.v10011, maskMove31), (EN.Certificate.SharedKeys.v12738, maskMove21), (EN.Certificate.SharedKeys.v09577, maskMove40), (EN.Certificate.SharedKeys.v12570, maskMove22), (EN.Certificate.SharedKeys.v10011, maskMove32), (EN.Certificate.SharedKeys.v12738, maskMove23), (EN.Certificate.SharedKeys.v12827, maskMove38), (EN.Certificate.SharedKeys.v13028, maskMove24), (EN.Certificate.SharedKeys.v13136, maskMove33), (EN.Certificate.SharedKeys.v13387, maskMove25)]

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
  replayPatternAt 4 ⟨633, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-10361) 1048576, #[(⟨6, 633, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2297, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6645, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6652, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39539, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39541, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39667, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39673, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39923, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40499, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40567, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40573, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04559, maskMove10), (EN.Certificate.SharedKeys.v16151, maskMove41), (EN.Certificate.SharedKeys.v16549, maskMove42), (EN.Certificate.SharedKeys.v16573, maskMove43), (EN.Certificate.SharedKeys.v17822, maskMove44), (EN.Certificate.SharedKeys.v16573, maskMove45), (EN.Certificate.SharedKeys.v17822, maskMove46), (EN.Certificate.SharedKeys.v17861, maskMove47), (EN.Certificate.SharedKeys.v21592, maskMove48), (EN.Certificate.SharedKeys.v21707, maskMove49), (EN.Certificate.SharedKeys.v22144, maskMove50), (EN.Certificate.SharedKeys.v22223, maskMove51), (EN.Certificate.SharedKeys.v22808, maskMove52), (EN.Certificate.SharedKeys.v22223, maskMove53), (EN.Certificate.SharedKeys.v22808, maskMove54), (EN.Certificate.SharedKeys.v22951, maskMove55), (EN.Certificate.SharedKeys.v23327, maskMove56), (EN.Certificate.SharedKeys.v21707, maskMove57), (EN.Certificate.SharedKeys.v22144, maskMove58), (EN.Certificate.SharedKeys.v22223, maskMove59), (EN.Certificate.SharedKeys.v22808, maskMove60), (EN.Certificate.SharedKeys.v22223, maskMove61), (EN.Certificate.SharedKeys.v22808, maskMove62), (EN.Certificate.SharedKeys.v22951, maskMove63), (EN.Certificate.SharedKeys.v23327, maskMove64), (EN.Certificate.SharedKeys.v23525, maskMove65), (EN.Certificate.SharedKeys.v23647, maskMove66), (EN.Certificate.SharedKeys.v23687, maskMove67), (EN.Certificate.SharedKeys.v23775, maskMove68), (EN.Certificate.SharedKeys.v23687, maskMove69), (EN.Certificate.SharedKeys.v23775, maskMove70), (EN.Certificate.SharedKeys.v23836, maskMove71), (EN.Certificate.SharedKeys.v23912, maskMove72)]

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
  replayPatternAt 4 ⟨633, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-793467) 67108864, #[(⟨6, 633, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6645, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39409, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39539, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39666, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39667, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39922, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39923, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40562, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40567, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40574, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04558, maskMove10), (EN.Certificate.SharedKeys.v16414, maskMove73), (EN.Certificate.SharedKeys.v16549, maskMove42), (EN.Certificate.SharedKeys.v17749, maskMove74), (EN.Certificate.SharedKeys.v17822, maskMove44), (EN.Certificate.SharedKeys.v17749, maskMove75), (EN.Certificate.SharedKeys.v17822, maskMove46), (EN.Certificate.SharedKeys.v21570, maskMove76), (EN.Certificate.SharedKeys.v21592, maskMove48), (EN.Certificate.SharedKeys.v22107, maskMove77), (EN.Certificate.SharedKeys.v22144, maskMove50), (EN.Certificate.SharedKeys.v22753, maskMove78), (EN.Certificate.SharedKeys.v22808, maskMove52), (EN.Certificate.SharedKeys.v22753, maskMove79), (EN.Certificate.SharedKeys.v22808, maskMove54), (EN.Certificate.SharedKeys.v23279, maskMove80), (EN.Certificate.SharedKeys.v23327, maskMove56), (EN.Certificate.SharedKeys.v22107, maskMove81), (EN.Certificate.SharedKeys.v22144, maskMove58), (EN.Certificate.SharedKeys.v22753, maskMove82), (EN.Certificate.SharedKeys.v22808, maskMove60), (EN.Certificate.SharedKeys.v22753, maskMove83), (EN.Certificate.SharedKeys.v22808, maskMove62), (EN.Certificate.SharedKeys.v23279, maskMove84), (EN.Certificate.SharedKeys.v23327, maskMove64), (EN.Certificate.SharedKeys.v23626, maskMove85), (EN.Certificate.SharedKeys.v23647, maskMove66), (EN.Certificate.SharedKeys.v23727, maskMove86), (EN.Certificate.SharedKeys.v23775, maskMove68), (EN.Certificate.SharedKeys.v23727, maskMove87), (EN.Certificate.SharedKeys.v23775, maskMove70), (EN.Certificate.SharedKeys.v23870, maskMove88), (EN.Certificate.SharedKeys.v23912, maskMove72)]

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
  replayPatternAt 4 ⟨633, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-294337) 67108864, #[(⟨6, 633, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2546, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39409, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39541, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39666, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39667, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39672, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39673, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39922, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39923, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40564, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04557, maskMove89), (EN.Certificate.SharedKeys.v16431, maskMove90), (EN.Certificate.SharedKeys.v16573, maskMove43), (EN.Certificate.SharedKeys.v17749, maskMove74), (EN.Certificate.SharedKeys.v17822, maskMove44), (EN.Certificate.SharedKeys.v17777, maskMove91), (EN.Certificate.SharedKeys.v17861, maskMove47), (EN.Certificate.SharedKeys.v21570, maskMove76), (EN.Certificate.SharedKeys.v21592, maskMove48), (EN.Certificate.SharedKeys.v22178, maskMove92), (EN.Certificate.SharedKeys.v22223, maskMove51), (EN.Certificate.SharedKeys.v22753, maskMove78), (EN.Certificate.SharedKeys.v22808, maskMove52), (EN.Certificate.SharedKeys.v22912, maskMove93), (EN.Certificate.SharedKeys.v22951, maskMove55), (EN.Certificate.SharedKeys.v23279, maskMove80), (EN.Certificate.SharedKeys.v23327, maskMove56), (EN.Certificate.SharedKeys.v22178, maskMove94), (EN.Certificate.SharedKeys.v22223, maskMove59), (EN.Certificate.SharedKeys.v22753, maskMove82), (EN.Certificate.SharedKeys.v22808, maskMove60), (EN.Certificate.SharedKeys.v22912, maskMove95), (EN.Certificate.SharedKeys.v22951, maskMove63), (EN.Certificate.SharedKeys.v23279, maskMove84), (EN.Certificate.SharedKeys.v23327, maskMove64), (EN.Certificate.SharedKeys.v23664, maskMove96), (EN.Certificate.SharedKeys.v23687, maskMove67), (EN.Certificate.SharedKeys.v23727, maskMove86), (EN.Certificate.SharedKeys.v23775, maskMove68), (EN.Certificate.SharedKeys.v23802, maskMove97), (EN.Certificate.SharedKeys.v23836, maskMove71), (EN.Certificate.SharedKeys.v23870, maskMove88), (EN.Certificate.SharedKeys.v23912, maskMove72)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowMaskMovesOK pattern8 sizeOK8 2 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-294337) 67108864, #[(⟨6, 633, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2546, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39409, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39541, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39666, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39667, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39672, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39673, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39922, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39923, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40564, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨633, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (263829) 33554432, #[(⟨6, 633, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39459, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39541, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39666, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39667, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39672, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40562, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40565, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40566, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40567, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40572, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04556, maskMove98), (EN.Certificate.SharedKeys.v21642, maskMove99), (EN.Certificate.SharedKeys.v21707, maskMove49), (EN.Certificate.SharedKeys.v22107, maskMove77), (EN.Certificate.SharedKeys.v22144, maskMove50), (EN.Certificate.SharedKeys.v22178, maskMove92), (EN.Certificate.SharedKeys.v22223, maskMove51), (EN.Certificate.SharedKeys.v22753, maskMove78), (EN.Certificate.SharedKeys.v22808, maskMove52), (EN.Certificate.SharedKeys.v22178, maskMove100), (EN.Certificate.SharedKeys.v22223, maskMove53), (EN.Certificate.SharedKeys.v22753, maskMove79), (EN.Certificate.SharedKeys.v22808, maskMove54), (EN.Certificate.SharedKeys.v22912, maskMove93), (EN.Certificate.SharedKeys.v22951, maskMove55), (EN.Certificate.SharedKeys.v23279, maskMove80), (EN.Certificate.SharedKeys.v23327, maskMove56), (EN.Certificate.SharedKeys.v23500, maskMove101), (EN.Certificate.SharedKeys.v23525, maskMove65), (EN.Certificate.SharedKeys.v23626, maskMove85), (EN.Certificate.SharedKeys.v23647, maskMove66), (EN.Certificate.SharedKeys.v23664, maskMove96), (EN.Certificate.SharedKeys.v23687, maskMove67), (EN.Certificate.SharedKeys.v23727, maskMove86), (EN.Certificate.SharedKeys.v23775, maskMove68), (EN.Certificate.SharedKeys.v23664, maskMove102), (EN.Certificate.SharedKeys.v23687, maskMove69), (EN.Certificate.SharedKeys.v23727, maskMove87), (EN.Certificate.SharedKeys.v23775, maskMove70), (EN.Certificate.SharedKeys.v23802, maskMove97), (EN.Certificate.SharedKeys.v23836, maskMove71), (EN.Certificate.SharedKeys.v23870, maskMove88), (EN.Certificate.SharedKeys.v23912, maskMove72)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowMaskMovesOK pattern10 sizeOK10 4 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (263829) 33554432, #[(⟨6, 633, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39459, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39541, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39666, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39667, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39672, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40562, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40565, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40566, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40567, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40572, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 2), #[0, 0, 2, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-676005) 67108864, #[(⟨4, 31, 1, 1, #[0, 0, 2, 0]⟩, 1), (⟨4, 31, 1, 1, #[0, 0, 3, 0]⟩, -1), (⟨5, 187, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 254, 1, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00584, maskMove103), (EN.Certificate.SharedKeys.v02048, maskMove104), (EN.Certificate.SharedKeys.v02799, maskMove105), (EN.Certificate.SharedKeys.v03028, maskMove106), (EN.Certificate.SharedKeys.v03344, maskMove107), (EN.Certificate.SharedKeys.v03109, maskMove108), (EN.Certificate.SharedKeys.v03530, maskMove109), (EN.Certificate.SharedKeys.v03608, maskMove110), (EN.Certificate.SharedKeys.v03707, maskMove111)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowMaskMovesOK pattern12 sizeOK12 2 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 2), #[0, 0, 2, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-104195) 4194304, #[(⟨4, 31, 1, 1, #[0, 0, 2, 0]⟩, 1), (⟨4, 31, 1, 1, #[1, 0, 2, 0]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 495, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00600, maskMove103), (EN.Certificate.SharedKeys.v01529, maskMove112), (EN.Certificate.SharedKeys.v01781, maskMove113), (EN.Certificate.SharedKeys.v02799, maskMove105), (EN.Certificate.SharedKeys.v03344, maskMove107), (EN.Certificate.SharedKeys.v02929, maskMove114), (EN.Certificate.SharedKeys.v03466, maskMove115), (EN.Certificate.SharedKeys.v03530, maskMove109), (EN.Certificate.SharedKeys.v03707, maskMove111)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowMaskMovesOK pattern13 sizeOK13 0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 2), #[0, 0, 2, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-536455) 33554432, #[(⟨4, 31, 1, 1, #[0, 0, 2, 0]⟩, 1), (⟨4, 31, 1, 1, #[0, 1, 2, 0]⟩, -1), (⟨5, 63, 4, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 223, 4, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 127, 1, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00590, maskMove103), (EN.Certificate.SharedKeys.v01666, maskMove116), (EN.Certificate.SharedKeys.v01781, maskMove113), (EN.Certificate.SharedKeys.v03028, maskMove106), (EN.Certificate.SharedKeys.v03344, maskMove107), (EN.Certificate.SharedKeys.v03057, maskMove117), (EN.Certificate.SharedKeys.v03466, maskMove115), (EN.Certificate.SharedKeys.v03608, maskMove110), (EN.Certificate.SharedKeys.v03707, maskMove111)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowMaskMovesOK pattern14 sizeOK14 1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (0, 2), #[0, 0, 2, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-823427) 33554432, #[(⟨4, 31, 1, 1, #[0, 0, 2, 0]⟩, 1), (⟨4, 31, 1, 1, #[0, 0, 2, 1]⟩, -1), (⟨5, 187, 5, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 254, 1, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 495, 0, 0, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 223, 6, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 495, 5, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 255, 3, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 511, 2, 2, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00583, maskMove103), (EN.Certificate.SharedKeys.v02244, maskMove118), (EN.Certificate.SharedKeys.v02929, maskMove114), (EN.Certificate.SharedKeys.v03057, maskMove117), (EN.Certificate.SharedKeys.v03466, maskMove115), (EN.Certificate.SharedKeys.v03109, maskMove108), (EN.Certificate.SharedKeys.v03530, maskMove109), (EN.Certificate.SharedKeys.v03608, maskMove110), (EN.Certificate.SharedKeys.v03707, maskMove111)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowMaskMovesOK pattern15 sizeOK15 3 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 3 row15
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

end EN.Certificate.ReplayDegreeRows.Rows03472
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03488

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
  source := 635
  destination := 635
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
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
  source := 2683
  destination := 763
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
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
  source := 8827
  destination := 766
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 9083
  destination := 1789
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 4
  source := 10875
  destination := 1789
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 4
  source := 11131
  destination := 5879
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 4
  source := 17019
  destination := 5911
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 17275
  destination := 5943
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 19067
  destination := 5943
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 19323
  destination := 6007
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 4
  source := 25211
  destination := 5949
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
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
  source := 27259
  destination := 6011
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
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
  source := 875
  destination := 695
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 2923
  destination := 955
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 9067
  destination := 1781
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 11115
  destination := 5875
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 17259
  destination := 1885
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 19307
  destination := 2013
  witness := ⟨#[3, 0, 1, 5, 2, 4], #[1, 2, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 25451
  destination := 6010
  witness := ⟨#[0, 2, 4, 3, 5, 1], #[0, 5, 1, 3, 2, 4]⟩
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
  source := 2667
  destination := 695
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 10859
  destination := 1781
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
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
  source := 27243
  destination := 6010
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 8811
  destination := 758
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 25195
  destination := 5948
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 4
  source := 17003
  destination := 1780
  witness := ⟨#[3, 1, 2, 4, 0, 5], #[4, 1, 2, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 2299
  destination := 2299
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 3323
  destination := 2555
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 18683
  destination := 2555
  witness := ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 19707
  destination := 6647
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 133371
  destination := 2558
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 134395
  destination := 6653
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 149755
  destination := 6653
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 150779
  destination := 39415
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 526587
  destination := 39479
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 527611
  destination := 39543
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 542971
  destination := 39543
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 543995
  destination := 39671
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 657659
  destination := 39549
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 658683
  destination := 39675
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 674043
  destination := 39675
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 675067
  destination := 39927
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1050875
  destination := 39479
  witness := ⟨#[0, 2, 3, 4, 6, 1, 5], #[0, 5, 1, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1051899
  destination := 39543
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1067259
  destination := 39543
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1068283
  destination := 39671
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1181947
  destination := 39549
  witness := ⟨#[0, 3, 4, 2, 6, 5, 1], #[0, 6, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1182971
  destination := 39675
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1198331
  destination := 39675
  witness := ⟨#[0, 4, 2, 3, 6, 5, 1], #[0, 6, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1199355
  destination := 39927
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1575163
  destination := 40503
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1576187
  destination := 40567
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1591547
  destination := 40567
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1592571
  destination := 40695
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1706235
  destination := 40573
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1707259
  destination := 40699
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1722619
  destination := 40699
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1723643
  destination := 40703
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 3291
  destination := 2547
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 19675
  destination := 6643
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 134363
  destination := 6645
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 150747
  destination := 39411
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 527579
  destination := 39542
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 543963
  destination := 39670
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 658651
  destination := 39674
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 675035
  destination := 39926
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1051867
  destination := 39542
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1068251
  destination := 39670
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1182939
  destination := 39674
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1199323
  destination := 39926
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1576155
  destination := 40566
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1592539
  destination := 40694
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1707227
  destination := 40698
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1723611
  destination := 40702
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 18651
  destination := 2547
  witness := ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 149723
  destination := 6645
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 542939
  destination := 39542
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 674011
  destination := 39674
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 1067227
  destination := 39542
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1198299
  destination := 39674
  witness := ⟨#[0, 4, 2, 3, 6, 5, 1], #[0, 6, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 1591515
  destination := 40566
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1722587
  destination := 40698
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 133339
  destination := 2550
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 657627
  destination := 39548
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 1181915
  destination := 39548
  witness := ⟨#[0, 3, 4, 2, 6, 5, 1], #[0, 6, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 1706203
  destination := 40572
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 635
  destination := 635
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 526555
  destination := 39463
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 1575131
  destination := 40502
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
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
  source := 311
  destination := 187
  witness := ⟨#[1, 2, 0, 3, 4], #[2, 0, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 3
  source := 319
  destination := 223
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 3
  source := 375
  destination := 223
  witness := ⟨#[2, 0, 1, 3, 4], #[1, 2, 0, 3, 4]⟩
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
  source := 823
  destination := 254
  witness := ⟨#[2, 3, 0, 1, 4], #[2, 3, 0, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 3
  source := 831
  destination := 495
  witness := ⟨#[0, 3, 1, 2, 4], #[0, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 3
  source := 887
  destination := 495
  witness := ⟨#[3, 0, 1, 2, 4], #[1, 2, 3, 0, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 3
  source := 895
  destination := 511
  witness := ⟨#[0, 1, 3, 4, 2], #[0, 1, 4, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 3
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 3
  source := 127
  destination := 127
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 3
  source := 575
  destination := 223
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 3
  source := 639
  destination := 255
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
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
  source := 631
  destination := 223
  witness := ⟨#[2, 0, 3, 1, 4], #[1, 3, 0, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 4
  source := 17275
  destination := 5943
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 4
  source := 19323
  destination := 6007
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-149205) 67108864, #[(⟨5, 187, 0, 0, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 0, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02048, maskMove0), (EN.Certificate.SharedKeys.v04565, maskMove1), (EN.Certificate.SharedKeys.v06409, maskMove2), (EN.Certificate.SharedKeys.v06465, maskMove3), (EN.Certificate.SharedKeys.v08914, maskMove4), (EN.Certificate.SharedKeys.v06661, maskMove5), (EN.Certificate.SharedKeys.v09183, maskMove6), (EN.Certificate.SharedKeys.v09223, maskMove7), (EN.Certificate.SharedKeys.v12142, maskMove8), (EN.Certificate.SharedKeys.v12377, maskMove9), (EN.Certificate.SharedKeys.v12649, maskMove10), (EN.Certificate.SharedKeys.v12677, maskMove11), (EN.Certificate.SharedKeys.v13419, maskMove12), (EN.Certificate.SharedKeys.v12880, maskMove13), (EN.Certificate.SharedKeys.v13667, maskMove14), (EN.Certificate.SharedKeys.v13728, maskMove15), (EN.Certificate.SharedKeys.v14246, maskMove16)]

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
  replayPatternAt 3 ⟨187, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-1436517) 67108864, #[(⟨5, 187, 0, 0, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 0, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02047, maskMove0), (EN.Certificate.SharedKeys.v05218, maskMove17), (EN.Certificate.SharedKeys.v06409, maskMove2), (EN.Certificate.SharedKeys.v07500, maskMove18), (EN.Certificate.SharedKeys.v08914, maskMove4), (EN.Certificate.SharedKeys.v08662, maskMove19), (EN.Certificate.SharedKeys.v09183, maskMove6), (EN.Certificate.SharedKeys.v12024, maskMove20), (EN.Certificate.SharedKeys.v12142, maskMove8), (EN.Certificate.SharedKeys.v09858, maskMove21), (EN.Certificate.SharedKeys.v12649, maskMove10), (EN.Certificate.SharedKeys.v10998, maskMove22), (EN.Certificate.SharedKeys.v13419, maskMove12), (EN.Certificate.SharedKeys.v13464, maskMove23), (EN.Certificate.SharedKeys.v13667, maskMove14), (EN.Certificate.SharedKeys.v13970, maskMove24), (EN.Certificate.SharedKeys.v14246, maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowMaskMovesOK pattern1 sizeOK1 1 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-1690163) 67108864, #[(⟨5, 187, 0, 0, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 0, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02046, maskMove0), (EN.Certificate.SharedKeys.v05372, maskMove25), (EN.Certificate.SharedKeys.v06465, maskMove3), (EN.Certificate.SharedKeys.v07500, maskMove18), (EN.Certificate.SharedKeys.v08914, maskMove4), (EN.Certificate.SharedKeys.v08718, maskMove26), (EN.Certificate.SharedKeys.v09223, maskMove7), (EN.Certificate.SharedKeys.v12024, maskMove20), (EN.Certificate.SharedKeys.v12142, maskMove8), (EN.Certificate.SharedKeys.v09984, maskMove27), (EN.Certificate.SharedKeys.v12677, maskMove11), (EN.Certificate.SharedKeys.v10998, maskMove22), (EN.Certificate.SharedKeys.v13419, maskMove12), (EN.Certificate.SharedKeys.v13525, maskMove28), (EN.Certificate.SharedKeys.v13728, maskMove15), (EN.Certificate.SharedKeys.v13970, maskMove24), (EN.Certificate.SharedKeys.v14246, maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowMaskMovesOK pattern2 sizeOK2 2 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-1022067) 67108864, #[(⟨5, 187, 0, 0, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 0, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 758, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02045, maskMove0), (EN.Certificate.SharedKeys.v05827, maskMove29), (EN.Certificate.SharedKeys.v06661, maskMove5), (EN.Certificate.SharedKeys.v08662, maskMove19), (EN.Certificate.SharedKeys.v09183, maskMove6), (EN.Certificate.SharedKeys.v08718, maskMove26), (EN.Certificate.SharedKeys.v09223, maskMove7), (EN.Certificate.SharedKeys.v12024, maskMove20), (EN.Certificate.SharedKeys.v12142, maskMove8), (EN.Certificate.SharedKeys.v12752, maskMove30), (EN.Certificate.SharedKeys.v12880, maskMove13), (EN.Certificate.SharedKeys.v13464, maskMove23), (EN.Certificate.SharedKeys.v13667, maskMove14), (EN.Certificate.SharedKeys.v13525, maskMove28), (EN.Certificate.SharedKeys.v13728, maskMove15), (EN.Certificate.SharedKeys.v13970, maskMove24), (EN.Certificate.SharedKeys.v14246, maskMove16)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowMaskMovesOK pattern3 sizeOK3 3 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-503279) 33554432, #[(⟨5, 187, 0, 0, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 0, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1780, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5911, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02044, maskMove0), (EN.Certificate.SharedKeys.v08619, maskMove31), (EN.Certificate.SharedKeys.v12377, maskMove9), (EN.Certificate.SharedKeys.v09858, maskMove21), (EN.Certificate.SharedKeys.v12649, maskMove10), (EN.Certificate.SharedKeys.v09984, maskMove27), (EN.Certificate.SharedKeys.v12677, maskMove11), (EN.Certificate.SharedKeys.v10998, maskMove22), (EN.Certificate.SharedKeys.v13419, maskMove12), (EN.Certificate.SharedKeys.v12752, maskMove30), (EN.Certificate.SharedKeys.v12880, maskMove13), (EN.Certificate.SharedKeys.v13464, maskMove23), (EN.Certificate.SharedKeys.v13667, maskMove14), (EN.Certificate.SharedKeys.v13525, maskMove28), (EN.Certificate.SharedKeys.v13728, maskMove15), (EN.Certificate.SharedKeys.v13970, maskMove24), (EN.Certificate.SharedKeys.v14246, maskMove16)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowMaskMovesOK pattern4 sizeOK4 4 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨635, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-542853) 33554432, #[(⟨6, 635, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39671, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39549, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39927, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40503, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04565, maskMove1), (EN.Certificate.SharedKeys.v16152, maskMove32), (EN.Certificate.SharedKeys.v16579, maskMove33), (EN.Certificate.SharedKeys.v16587, maskMove34), (EN.Certificate.SharedKeys.v17823, maskMove35), (EN.Certificate.SharedKeys.v16616, maskMove36), (EN.Certificate.SharedKeys.v17867, maskMove37), (EN.Certificate.SharedKeys.v17873, maskMove38), (EN.Certificate.SharedKeys.v21593, maskMove39), (EN.Certificate.SharedKeys.v21715, maskMove40), (EN.Certificate.SharedKeys.v22281, maskMove41), (EN.Certificate.SharedKeys.v22290, maskMove42), (EN.Certificate.SharedKeys.v22851, maskMove43), (EN.Certificate.SharedKeys.v22365, maskMove44), (EN.Certificate.SharedKeys.v23021, maskMove45), (EN.Certificate.SharedKeys.v23031, maskMove46), (EN.Certificate.SharedKeys.v23379, maskMove47), (EN.Certificate.SharedKeys.v21715, maskMove48), (EN.Certificate.SharedKeys.v22281, maskMove49), (EN.Certificate.SharedKeys.v22290, maskMove50), (EN.Certificate.SharedKeys.v22851, maskMove51), (EN.Certificate.SharedKeys.v22365, maskMove52), (EN.Certificate.SharedKeys.v23021, maskMove53), (EN.Certificate.SharedKeys.v23031, maskMove54), (EN.Certificate.SharedKeys.v23379, maskMove55), (EN.Certificate.SharedKeys.v23553, maskMove56), (EN.Certificate.SharedKeys.v23737, maskMove57), (EN.Certificate.SharedKeys.v23745, maskMove58), (EN.Certificate.SharedKeys.v23937, maskMove59), (EN.Certificate.SharedKeys.v23810, maskMove60), (EN.Certificate.SharedKeys.v23989, maskMove61), (EN.Certificate.SharedKeys.v23998, maskMove62), (EN.Certificate.SharedKeys.v24084, maskMove63)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowMaskMovesOK pattern5 sizeOK5 0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨635, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (1165985) 67108864, #[(⟨6, 635, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2547, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39670, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39671, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39674, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39926, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39927, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40566, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04564, maskMove1), (EN.Certificate.SharedKeys.v16437, maskMove64), (EN.Certificate.SharedKeys.v16579, maskMove33), (EN.Certificate.SharedKeys.v17751, maskMove65), (EN.Certificate.SharedKeys.v17823, maskMove35), (EN.Certificate.SharedKeys.v17786, maskMove66), (EN.Certificate.SharedKeys.v17867, maskMove37), (EN.Certificate.SharedKeys.v21572, maskMove67), (EN.Certificate.SharedKeys.v21593, maskMove39), (EN.Certificate.SharedKeys.v22226, maskMove68), (EN.Certificate.SharedKeys.v22281, maskMove41), (EN.Certificate.SharedKeys.v22809, maskMove69), (EN.Certificate.SharedKeys.v22851, maskMove43), (EN.Certificate.SharedKeys.v22955, maskMove70), (EN.Certificate.SharedKeys.v23021, maskMove45), (EN.Certificate.SharedKeys.v23328, maskMove71), (EN.Certificate.SharedKeys.v23379, maskMove47), (EN.Certificate.SharedKeys.v22226, maskMove72), (EN.Certificate.SharedKeys.v22281, maskMove49), (EN.Certificate.SharedKeys.v22809, maskMove73), (EN.Certificate.SharedKeys.v22851, maskMove51), (EN.Certificate.SharedKeys.v22955, maskMove74), (EN.Certificate.SharedKeys.v23021, maskMove53), (EN.Certificate.SharedKeys.v23328, maskMove75), (EN.Certificate.SharedKeys.v23379, maskMove55), (EN.Certificate.SharedKeys.v23689, maskMove76), (EN.Certificate.SharedKeys.v23737, maskMove57), (EN.Certificate.SharedKeys.v23913, maskMove77), (EN.Certificate.SharedKeys.v23937, maskMove59), (EN.Certificate.SharedKeys.v23956, maskMove78), (EN.Certificate.SharedKeys.v23989, maskMove61), (EN.Certificate.SharedKeys.v24039, maskMove79), (EN.Certificate.SharedKeys.v24084, maskMove63)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowMaskMovesOK pattern6 sizeOK6 1 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨635, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (184707) 16777216, #[(⟨6, 635, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2547, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39670, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39671, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39674, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39926, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39927, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40566, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04563, maskMove1), (EN.Certificate.SharedKeys.v16444, maskMove80), (EN.Certificate.SharedKeys.v16587, maskMove34), (EN.Certificate.SharedKeys.v17751, maskMove65), (EN.Certificate.SharedKeys.v17823, maskMove35), (EN.Certificate.SharedKeys.v17794, maskMove81), (EN.Certificate.SharedKeys.v17873, maskMove38), (EN.Certificate.SharedKeys.v21572, maskMove67), (EN.Certificate.SharedKeys.v21593, maskMove39), (EN.Certificate.SharedKeys.v22235, maskMove82), (EN.Certificate.SharedKeys.v22290, maskMove42), (EN.Certificate.SharedKeys.v22809, maskMove69), (EN.Certificate.SharedKeys.v22851, maskMove43), (EN.Certificate.SharedKeys.v22965, maskMove83), (EN.Certificate.SharedKeys.v23031, maskMove46), (EN.Certificate.SharedKeys.v23328, maskMove71), (EN.Certificate.SharedKeys.v23379, maskMove47), (EN.Certificate.SharedKeys.v22235, maskMove84), (EN.Certificate.SharedKeys.v22290, maskMove50), (EN.Certificate.SharedKeys.v22809, maskMove73), (EN.Certificate.SharedKeys.v22851, maskMove51), (EN.Certificate.SharedKeys.v22965, maskMove85), (EN.Certificate.SharedKeys.v23031, maskMove54), (EN.Certificate.SharedKeys.v23328, maskMove75), (EN.Certificate.SharedKeys.v23379, maskMove55), (EN.Certificate.SharedKeys.v23697, maskMove86), (EN.Certificate.SharedKeys.v23745, maskMove58), (EN.Certificate.SharedKeys.v23913, maskMove77), (EN.Certificate.SharedKeys.v23937, maskMove59), (EN.Certificate.SharedKeys.v23965, maskMove87), (EN.Certificate.SharedKeys.v23998, maskMove62), (EN.Certificate.SharedKeys.v24039, maskMove79), (EN.Certificate.SharedKeys.v24084, maskMove63)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowMaskMovesOK pattern7 sizeOK7 2 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨635, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-149747) 8388608, #[(⟨6, 635, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2550, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39549, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39674, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39674, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39926, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39927, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40572, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04562, maskMove1), (EN.Certificate.SharedKeys.v16466, maskMove88), (EN.Certificate.SharedKeys.v16616, maskMove36), (EN.Certificate.SharedKeys.v17786, maskMove66), (EN.Certificate.SharedKeys.v17867, maskMove37), (EN.Certificate.SharedKeys.v17794, maskMove81), (EN.Certificate.SharedKeys.v17873, maskMove38), (EN.Certificate.SharedKeys.v21572, maskMove67), (EN.Certificate.SharedKeys.v21593, maskMove39), (EN.Certificate.SharedKeys.v22326, maskMove89), (EN.Certificate.SharedKeys.v22365, maskMove44), (EN.Certificate.SharedKeys.v22955, maskMove70), (EN.Certificate.SharedKeys.v23021, maskMove45), (EN.Certificate.SharedKeys.v22965, maskMove83), (EN.Certificate.SharedKeys.v23031, maskMove46), (EN.Certificate.SharedKeys.v23328, maskMove71), (EN.Certificate.SharedKeys.v23379, maskMove47), (EN.Certificate.SharedKeys.v22326, maskMove90), (EN.Certificate.SharedKeys.v22365, maskMove52), (EN.Certificate.SharedKeys.v22955, maskMove74), (EN.Certificate.SharedKeys.v23021, maskMove53), (EN.Certificate.SharedKeys.v22965, maskMove85), (EN.Certificate.SharedKeys.v23031, maskMove54), (EN.Certificate.SharedKeys.v23328, maskMove75), (EN.Certificate.SharedKeys.v23379, maskMove55), (EN.Certificate.SharedKeys.v23776, maskMove91), (EN.Certificate.SharedKeys.v23810, maskMove60), (EN.Certificate.SharedKeys.v23956, maskMove78), (EN.Certificate.SharedKeys.v23989, maskMove61), (EN.Certificate.SharedKeys.v23965, maskMove87), (EN.Certificate.SharedKeys.v23998, maskMove62), (EN.Certificate.SharedKeys.v24039, maskMove79), (EN.Certificate.SharedKeys.v24084, maskMove63)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowMaskMovesOK pattern8 sizeOK8 3 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨635, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (2205) 4194304, #[(⟨6, 635, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39463, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04561, maskMove92), (EN.Certificate.SharedKeys.v21649, maskMove93), (EN.Certificate.SharedKeys.v21715, maskMove40), (EN.Certificate.SharedKeys.v22226, maskMove68), (EN.Certificate.SharedKeys.v22281, maskMove41), (EN.Certificate.SharedKeys.v22235, maskMove82), (EN.Certificate.SharedKeys.v22290, maskMove42), (EN.Certificate.SharedKeys.v22809, maskMove69), (EN.Certificate.SharedKeys.v22851, maskMove43), (EN.Certificate.SharedKeys.v22326, maskMove89), (EN.Certificate.SharedKeys.v22365, maskMove44), (EN.Certificate.SharedKeys.v22955, maskMove70), (EN.Certificate.SharedKeys.v23021, maskMove45), (EN.Certificate.SharedKeys.v22965, maskMove83), (EN.Certificate.SharedKeys.v23031, maskMove46), (EN.Certificate.SharedKeys.v23328, maskMove71), (EN.Certificate.SharedKeys.v23379, maskMove47), (EN.Certificate.SharedKeys.v23526, maskMove94), (EN.Certificate.SharedKeys.v23553, maskMove56), (EN.Certificate.SharedKeys.v23689, maskMove76), (EN.Certificate.SharedKeys.v23737, maskMove57), (EN.Certificate.SharedKeys.v23697, maskMove86), (EN.Certificate.SharedKeys.v23745, maskMove58), (EN.Certificate.SharedKeys.v23913, maskMove77), (EN.Certificate.SharedKeys.v23937, maskMove59), (EN.Certificate.SharedKeys.v23776, maskMove91), (EN.Certificate.SharedKeys.v23810, maskMove60), (EN.Certificate.SharedKeys.v23956, maskMove78), (EN.Certificate.SharedKeys.v23989, maskMove61), (EN.Certificate.SharedKeys.v23965, maskMove87), (EN.Certificate.SharedKeys.v23998, maskMove62), (EN.Certificate.SharedKeys.v24039, maskMove79), (EN.Certificate.SharedKeys.v24084, maskMove63)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowMaskMovesOK pattern9 sizeOK9 4 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (2205) 4194304, #[(⟨6, 635, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39463, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39926, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (1, 2), #[0, 0, 2, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-3723559) 67108864, #[(⟨4, 31, 1, 3, #[0, 0, 2, 0]⟩, 1), (⟨4, 31, 1, 3, #[0, 0, 3, 0]⟩, -1), (⟨5, 187, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[0, 2, 0, 0, 0]⟩, -2), (⟨5, 255, 1, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 254, 1, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 495, 0, 5, #[0, 2, 0, 0, 0]⟩, -2), (⟨5, 511, 2, 5, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00643, maskMove95), (EN.Certificate.SharedKeys.v02064, maskMove96), (EN.Certificate.SharedKeys.v02875, maskMove97), (EN.Certificate.SharedKeys.v02875, maskMove98), (EN.Certificate.SharedKeys.v03402, maskMove99), (EN.Certificate.SharedKeys.v03125, maskMove100), (EN.Certificate.SharedKeys.v03575, maskMove101), (EN.Certificate.SharedKeys.v03575, maskMove102), (EN.Certificate.SharedKeys.v03735, maskMove103)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowMaskMovesOK pattern11 sizeOK11 2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (1, 2), #[0, 0, 2, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-249281) 4194304, #[(⟨4, 31, 1, 3, #[0, 0, 2, 0]⟩, 1), (⟨4, 31, 1, 3, #[0, 1, 2, 0]⟩, -1), (⟨5, 63, 1, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 255, 1, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 495, 0, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 511, 2, 5, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00649, maskMove104), (EN.Certificate.SharedKeys.v01587, maskMove105), (EN.Certificate.SharedKeys.v01813, maskMove106), (EN.Certificate.SharedKeys.v02875, maskMove97), (EN.Certificate.SharedKeys.v03402, maskMove99), (EN.Certificate.SharedKeys.v03005, maskMove107), (EN.Certificate.SharedKeys.v03482, maskMove108), (EN.Certificate.SharedKeys.v03575, maskMove101), (EN.Certificate.SharedKeys.v03735, maskMove103)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowMaskMovesOK pattern12 sizeOK12 0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-249281) 4194304, #[(⟨4, 31, 1, 3, #[0, 0, 2, 0]⟩, 1), (⟨4, 31, 1, 3, #[0, 1, 2, 0]⟩, -1), (⟨5, 63, 1, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 223, 0, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 127, 1, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 255, 1, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 495, 0, 5, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 255, 3, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 511, 2, 5, #[0, 0, 0, 2, 0]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  replayPatternAt 2 ⟨31, (0, 2), (1, 2), #[0, 0, 2, 0]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-6339641) 67108864, #[(⟨4, 31, 1, 3, #[0, 0, 2, 0]⟩, 1), (⟨4, 31, 1, 3, #[0, 0, 2, 1]⟩, -1), (⟨5, 187, 5, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 254, 1, 2, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 0, 2, 0]⟩, -2), (⟨5, 495, 0, 5, #[0, 2, 0, 0, 0]⟩, -2), (⟨5, 255, 3, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 511, 2, 5, #[0, 0, 0, 2, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00642, maskMove95), (EN.Certificate.SharedKeys.v02265, maskMove109), (EN.Certificate.SharedKeys.v03005, maskMove107), (EN.Certificate.SharedKeys.v03005, maskMove110), (EN.Certificate.SharedKeys.v03482, maskMove108), (EN.Certificate.SharedKeys.v03125, maskMove100), (EN.Certificate.SharedKeys.v03575, maskMove101), (EN.Certificate.SharedKeys.v03575, maskMove102), (EN.Certificate.SharedKeys.v03735, maskMove103)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowMaskMovesOK pattern14 sizeOK14 3 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-523685) 33554432, #[(⟨5, 187, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1783, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5879, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6007, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6015, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02064, maskMove0), (EN.Certificate.SharedKeys.v04570, maskMove1), (EN.Certificate.SharedKeys.v06416, maskMove2), (EN.Certificate.SharedKeys.v06416, maskMove3), (EN.Certificate.SharedKeys.v08920, maskMove4), (EN.Certificate.SharedKeys.v06667, maskMove5), (EN.Certificate.SharedKeys.v09190, maskMove6), (EN.Certificate.SharedKeys.v09190, maskMove7), (EN.Certificate.SharedKeys.v12148, maskMove8), (EN.Certificate.SharedKeys.v12382, maskMove9), (EN.Certificate.SharedKeys.v12656, maskMove111), (EN.Certificate.SharedKeys.v12656, maskMove11), (EN.Certificate.SharedKeys.v13425, maskMove112), (EN.Certificate.SharedKeys.v12886, maskMove13), (EN.Certificate.SharedKeys.v13674, maskMove14), (EN.Certificate.SharedKeys.v13674, maskMove15), (EN.Certificate.SharedKeys.v14252, maskMove16)]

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

end EN.Certificate.ReplayDegreeRows.Rows03488
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03504

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 3
  source := 187
  destination := 187
  witness := ⟨#[0, 2, 1, 3, 4], #[0, 2, 1, 3, 4]⟩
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
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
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
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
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
  level := 3
  source := 187
  destination := 187
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 8811
  destination := 758
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 8827
  destination := 766
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 10859
  destination := 1781
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 10875
  destination := 1789
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 25195
  destination := 5948
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 25211
  destination := 5949
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 27243
  destination := 6010
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 27259
  destination := 6011
  witness := ⟨#[0, 4, 2, 3, 5, 1], #[0, 5, 2, 3, 1, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 17003
  destination := 1780
  witness := ⟨#[3, 1, 2, 4, 0, 5], #[4, 1, 2, 0, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 17019
  destination := 5911
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 19051
  destination := 1885
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 19067
  destination := 5943
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 635
  destination := 635
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 2299
  destination := 2299
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 3323
  destination := 2555
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 18683
  destination := 2555
  witness := ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 19707
  destination := 6647
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 133371
  destination := 2558
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 134395
  destination := 6653
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 149755
  destination := 6653
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 150779
  destination := 39415
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 526587
  destination := 39479
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 527611
  destination := 39543
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 542971
  destination := 39543
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 543995
  destination := 39671
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 657659
  destination := 39549
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 658683
  destination := 39675
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 674043
  destination := 39675
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 675067
  destination := 39927
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1050875
  destination := 39479
  witness := ⟨#[0, 2, 3, 4, 6, 1, 5], #[0, 5, 1, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1051899
  destination := 39543
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1067259
  destination := 39543
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1068283
  destination := 39671
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1181947
  destination := 39549
  witness := ⟨#[0, 3, 4, 2, 6, 5, 1], #[0, 6, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1182971
  destination := 39675
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1198331
  destination := 39675
  witness := ⟨#[0, 4, 2, 3, 6, 5, 1], #[0, 6, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1199355
  destination := 39927
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1575163
  destination := 40503
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1576187
  destination := 40567
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1591547
  destination := 40567
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1592571
  destination := 40695
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1706235
  destination := 40573
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1707259
  destination := 40699
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1722619
  destination := 40699
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1723643
  destination := 40703
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 635
  destination := 635
  witness := ⟨#[0, 2, 1, 3, 4, 5], #[0, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 3291
  destination := 2547
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 19675
  destination := 6643
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 134363
  destination := 6645
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 150747
  destination := 39411
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 527579
  destination := 39542
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 543963
  destination := 39670
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 658651
  destination := 39674
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 675035
  destination := 39926
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1051867
  destination := 39542
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1068251
  destination := 39670
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1182939
  destination := 39674
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1199323
  destination := 39926
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1576155
  destination := 40566
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1592539
  destination := 40694
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1707227
  destination := 40698
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1723611
  destination := 40702
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 133339
  destination := 2550
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 149723
  destination := 6645
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 657627
  destination := 39548
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 674011
  destination := 39674
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 1181915
  destination := 39548
  witness := ⟨#[0, 3, 4, 2, 6, 5, 1], #[0, 6, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1198299
  destination := 39674
  witness := ⟨#[0, 4, 2, 3, 6, 5, 1], #[0, 6, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 1706203
  destination := 40572
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1722587
  destination := 40698
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 635
  destination := 635
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 526555
  destination := 39463
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 542939
  destination := 39542
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 1575131
  destination := 40502
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 1591515
  destination := 40566
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 2683
  destination := 763
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 2667
  destination := 695
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-1022613) 33554432, #[(⟨5, 187, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02063, maskMove0), (EN.Certificate.SharedKeys.v05246, maskMove1), (EN.Certificate.SharedKeys.v06416, maskMove2), (EN.Certificate.SharedKeys.v07513, maskMove3), (EN.Certificate.SharedKeys.v08920, maskMove4), (EN.Certificate.SharedKeys.v08669, maskMove5), (EN.Certificate.SharedKeys.v09190, maskMove6), (EN.Certificate.SharedKeys.v12029, maskMove7), (EN.Certificate.SharedKeys.v12148, maskMove8), (EN.Certificate.SharedKeys.v09879, maskMove9), (EN.Certificate.SharedKeys.v12656, maskMove10), (EN.Certificate.SharedKeys.v11018, maskMove11), (EN.Certificate.SharedKeys.v13425, maskMove12), (EN.Certificate.SharedKeys.v13471, maskMove13), (EN.Certificate.SharedKeys.v13674, maskMove14), (EN.Certificate.SharedKeys.v13976, maskMove15), (EN.Certificate.SharedKeys.v14252, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowMaskMovesOK pattern0 sizeOK0 1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-1022613) 33554432, #[(⟨5, 187, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-2468759) 67108864, #[(⟨5, 187, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 1, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 758, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1789, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5875, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6011, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02062, maskMove17), (EN.Certificate.SharedKeys.v05833, maskMove18), (EN.Certificate.SharedKeys.v06667, maskMove19), (EN.Certificate.SharedKeys.v08669, maskMove5), (EN.Certificate.SharedKeys.v09190, maskMove6), (EN.Certificate.SharedKeys.v08669, maskMove20), (EN.Certificate.SharedKeys.v09190, maskMove21), (EN.Certificate.SharedKeys.v12029, maskMove7), (EN.Certificate.SharedKeys.v12148, maskMove8), (EN.Certificate.SharedKeys.v12758, maskMove22), (EN.Certificate.SharedKeys.v12886, maskMove23), (EN.Certificate.SharedKeys.v13471, maskMove13), (EN.Certificate.SharedKeys.v13674, maskMove14), (EN.Certificate.SharedKeys.v13471, maskMove24), (EN.Certificate.SharedKeys.v13674, maskMove25), (EN.Certificate.SharedKeys.v13976, maskMove15), (EN.Certificate.SharedKeys.v14252, maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowMaskMovesOK pattern2 sizeOK2 3 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-3286253) 67108864, #[(⟨5, 187, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1780, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5911, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 5943, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 2013, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6011, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 6014, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02061, maskMove17), (EN.Certificate.SharedKeys.v08633, maskMove26), (EN.Certificate.SharedKeys.v12382, maskMove27), (EN.Certificate.SharedKeys.v09879, maskMove9), (EN.Certificate.SharedKeys.v12656, maskMove10), (EN.Certificate.SharedKeys.v09879, maskMove28), (EN.Certificate.SharedKeys.v12656, maskMove29), (EN.Certificate.SharedKeys.v11018, maskMove11), (EN.Certificate.SharedKeys.v13425, maskMove12), (EN.Certificate.SharedKeys.v12758, maskMove22), (EN.Certificate.SharedKeys.v12886, maskMove23), (EN.Certificate.SharedKeys.v13471, maskMove13), (EN.Certificate.SharedKeys.v13674, maskMove14), (EN.Certificate.SharedKeys.v13471, maskMove24), (EN.Certificate.SharedKeys.v13674, maskMove25), (EN.Certificate.SharedKeys.v13976, maskMove15), (EN.Certificate.SharedKeys.v14252, maskMove16)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowMaskMovesOK pattern3 sizeOK3 4 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨635, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-2234495) 67108864, #[(⟨6, 635, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6647, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39415, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39671, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39549, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39927, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40503, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40695, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40703, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04570, maskMove30), (EN.Certificate.SharedKeys.v16153, maskMove31), (EN.Certificate.SharedKeys.v16580, maskMove32), (EN.Certificate.SharedKeys.v16580, maskMove33), (EN.Certificate.SharedKeys.v17824, maskMove34), (EN.Certificate.SharedKeys.v16617, maskMove35), (EN.Certificate.SharedKeys.v17868, maskMove36), (EN.Certificate.SharedKeys.v17868, maskMove37), (EN.Certificate.SharedKeys.v21594, maskMove38), (EN.Certificate.SharedKeys.v21716, maskMove39), (EN.Certificate.SharedKeys.v22282, maskMove40), (EN.Certificate.SharedKeys.v22282, maskMove41), (EN.Certificate.SharedKeys.v22852, maskMove42), (EN.Certificate.SharedKeys.v22366, maskMove43), (EN.Certificate.SharedKeys.v23022, maskMove44), (EN.Certificate.SharedKeys.v23022, maskMove45), (EN.Certificate.SharedKeys.v23380, maskMove46), (EN.Certificate.SharedKeys.v21716, maskMove47), (EN.Certificate.SharedKeys.v22282, maskMove48), (EN.Certificate.SharedKeys.v22282, maskMove49), (EN.Certificate.SharedKeys.v22852, maskMove50), (EN.Certificate.SharedKeys.v22366, maskMove51), (EN.Certificate.SharedKeys.v23022, maskMove52), (EN.Certificate.SharedKeys.v23022, maskMove53), (EN.Certificate.SharedKeys.v23380, maskMove54), (EN.Certificate.SharedKeys.v23554, maskMove55), (EN.Certificate.SharedKeys.v23738, maskMove56), (EN.Certificate.SharedKeys.v23738, maskMove57), (EN.Certificate.SharedKeys.v23938, maskMove58), (EN.Certificate.SharedKeys.v23811, maskMove59), (EN.Certificate.SharedKeys.v23990, maskMove60), (EN.Certificate.SharedKeys.v23990, maskMove61), (EN.Certificate.SharedKeys.v24085, maskMove62)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowMaskMovesOK pattern4 sizeOK4 0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨635, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (36419) 67108864, #[(⟨6, 635, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2547, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39670, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39671, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39674, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39926, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39927, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40566, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04569, maskMove63), (EN.Certificate.SharedKeys.v16438, maskMove64), (EN.Certificate.SharedKeys.v16580, maskMove32), (EN.Certificate.SharedKeys.v17752, maskMove65), (EN.Certificate.SharedKeys.v17824, maskMove34), (EN.Certificate.SharedKeys.v17787, maskMove66), (EN.Certificate.SharedKeys.v17868, maskMove36), (EN.Certificate.SharedKeys.v21573, maskMove67), (EN.Certificate.SharedKeys.v21594, maskMove38), (EN.Certificate.SharedKeys.v22227, maskMove68), (EN.Certificate.SharedKeys.v22282, maskMove40), (EN.Certificate.SharedKeys.v22810, maskMove69), (EN.Certificate.SharedKeys.v22852, maskMove42), (EN.Certificate.SharedKeys.v22956, maskMove70), (EN.Certificate.SharedKeys.v23022, maskMove44), (EN.Certificate.SharedKeys.v23329, maskMove71), (EN.Certificate.SharedKeys.v23380, maskMove46), (EN.Certificate.SharedKeys.v22227, maskMove72), (EN.Certificate.SharedKeys.v22282, maskMove48), (EN.Certificate.SharedKeys.v22810, maskMove73), (EN.Certificate.SharedKeys.v22852, maskMove50), (EN.Certificate.SharedKeys.v22956, maskMove74), (EN.Certificate.SharedKeys.v23022, maskMove52), (EN.Certificate.SharedKeys.v23329, maskMove75), (EN.Certificate.SharedKeys.v23380, maskMove54), (EN.Certificate.SharedKeys.v23690, maskMove76), (EN.Certificate.SharedKeys.v23738, maskMove56), (EN.Certificate.SharedKeys.v23914, maskMove77), (EN.Certificate.SharedKeys.v23938, maskMove58), (EN.Certificate.SharedKeys.v23957, maskMove78), (EN.Certificate.SharedKeys.v23990, maskMove60), (EN.Certificate.SharedKeys.v24040, maskMove79), (EN.Certificate.SharedKeys.v24085, maskMove62)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowMaskMovesOK pattern5 sizeOK5 1 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (36419) 67108864, #[(⟨6, 635, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2547, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6643, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39670, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39671, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39674, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39926, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39927, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40566, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40694, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40702, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨635, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-131451) 4194304, #[(⟨6, 635, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2550, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6653, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39411, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39549, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39674, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39675, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39926, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39927, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40572, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40699, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40702, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04568, maskMove30), (EN.Certificate.SharedKeys.v16467, maskMove80), (EN.Certificate.SharedKeys.v16617, maskMove35), (EN.Certificate.SharedKeys.v17787, maskMove66), (EN.Certificate.SharedKeys.v17868, maskMove36), (EN.Certificate.SharedKeys.v17787, maskMove81), (EN.Certificate.SharedKeys.v17868, maskMove37), (EN.Certificate.SharedKeys.v21573, maskMove67), (EN.Certificate.SharedKeys.v21594, maskMove38), (EN.Certificate.SharedKeys.v22327, maskMove82), (EN.Certificate.SharedKeys.v22366, maskMove43), (EN.Certificate.SharedKeys.v22956, maskMove70), (EN.Certificate.SharedKeys.v23022, maskMove44), (EN.Certificate.SharedKeys.v22956, maskMove83), (EN.Certificate.SharedKeys.v23022, maskMove45), (EN.Certificate.SharedKeys.v23329, maskMove71), (EN.Certificate.SharedKeys.v23380, maskMove46), (EN.Certificate.SharedKeys.v22327, maskMove84), (EN.Certificate.SharedKeys.v22366, maskMove51), (EN.Certificate.SharedKeys.v22956, maskMove74), (EN.Certificate.SharedKeys.v23022, maskMove52), (EN.Certificate.SharedKeys.v22956, maskMove85), (EN.Certificate.SharedKeys.v23022, maskMove53), (EN.Certificate.SharedKeys.v23329, maskMove75), (EN.Certificate.SharedKeys.v23380, maskMove54), (EN.Certificate.SharedKeys.v23777, maskMove86), (EN.Certificate.SharedKeys.v23811, maskMove59), (EN.Certificate.SharedKeys.v23957, maskMove78), (EN.Certificate.SharedKeys.v23990, maskMove60), (EN.Certificate.SharedKeys.v23957, maskMove87), (EN.Certificate.SharedKeys.v23990, maskMove61), (EN.Certificate.SharedKeys.v24040, maskMove79), (EN.Certificate.SharedKeys.v24085, maskMove62)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowMaskMovesOK pattern7 sizeOK7 3 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨635, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (1592479) 67108864, #[(⟨6, 635, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39463, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39670, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39926, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40567, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40694, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40699, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40702, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04567, maskMove88), (EN.Certificate.SharedKeys.v21650, maskMove89), (EN.Certificate.SharedKeys.v21716, maskMove39), (EN.Certificate.SharedKeys.v22227, maskMove68), (EN.Certificate.SharedKeys.v22282, maskMove40), (EN.Certificate.SharedKeys.v22227, maskMove90), (EN.Certificate.SharedKeys.v22282, maskMove41), (EN.Certificate.SharedKeys.v22810, maskMove69), (EN.Certificate.SharedKeys.v22852, maskMove42), (EN.Certificate.SharedKeys.v22327, maskMove82), (EN.Certificate.SharedKeys.v22366, maskMove43), (EN.Certificate.SharedKeys.v22956, maskMove70), (EN.Certificate.SharedKeys.v23022, maskMove44), (EN.Certificate.SharedKeys.v22956, maskMove83), (EN.Certificate.SharedKeys.v23022, maskMove45), (EN.Certificate.SharedKeys.v23329, maskMove71), (EN.Certificate.SharedKeys.v23380, maskMove46), (EN.Certificate.SharedKeys.v23527, maskMove91), (EN.Certificate.SharedKeys.v23554, maskMove55), (EN.Certificate.SharedKeys.v23690, maskMove76), (EN.Certificate.SharedKeys.v23738, maskMove56), (EN.Certificate.SharedKeys.v23690, maskMove92), (EN.Certificate.SharedKeys.v23738, maskMove57), (EN.Certificate.SharedKeys.v23914, maskMove77), (EN.Certificate.SharedKeys.v23938, maskMove58), (EN.Certificate.SharedKeys.v23777, maskMove86), (EN.Certificate.SharedKeys.v23811, maskMove59), (EN.Certificate.SharedKeys.v23957, maskMove78), (EN.Certificate.SharedKeys.v23990, maskMove60), (EN.Certificate.SharedKeys.v23957, maskMove87), (EN.Certificate.SharedKeys.v23990, maskMove61), (EN.Certificate.SharedKeys.v24040, maskMove79), (EN.Certificate.SharedKeys.v24085, maskMove62)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowMaskMovesOK pattern8 sizeOK8 4 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (1592479) 67108864, #[(⟨6, 635, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39463, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39542, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39543, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39670, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39548, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39674, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39675, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39926, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40502, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40567, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40694, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40699, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40702, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (984613) 67108864, #[(⟨5, 187, 0, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 635, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6007, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02085, maskMove17), (EN.Certificate.SharedKeys.v04577, maskMove30), (EN.Certificate.SharedKeys.v06430, maskMove2), (EN.Certificate.SharedKeys.v06479, maskMove93), (EN.Certificate.SharedKeys.v08934, maskMove4), (EN.Certificate.SharedKeys.v06681, maskMove19), (EN.Certificate.SharedKeys.v09196, maskMove6), (EN.Certificate.SharedKeys.v09236, maskMove21), (EN.Certificate.SharedKeys.v12154, maskMove8), (EN.Certificate.SharedKeys.v12347, maskMove27), (EN.Certificate.SharedKeys.v12663, maskMove10), (EN.Certificate.SharedKeys.v12684, maskMove29), (EN.Certificate.SharedKeys.v13432, maskMove12), (EN.Certificate.SharedKeys.v12893, maskMove23), (EN.Certificate.SharedKeys.v13681, maskMove14), (EN.Certificate.SharedKeys.v13735, maskMove25), (EN.Certificate.SharedKeys.v14259, maskMove16)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowMaskMovesOK pattern10 sizeOK10 0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-20553) 2097152, #[(⟨5, 187, 0, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 695, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02084, maskMove17), (EN.Certificate.SharedKeys.v05253, maskMove1), (EN.Certificate.SharedKeys.v06430, maskMove2), (EN.Certificate.SharedKeys.v07525, maskMove3), (EN.Certificate.SharedKeys.v08934, maskMove4), (EN.Certificate.SharedKeys.v08676, maskMove5), (EN.Certificate.SharedKeys.v09196, maskMove6), (EN.Certificate.SharedKeys.v12035, maskMove7), (EN.Certificate.SharedKeys.v12154, maskMove8), (EN.Certificate.SharedKeys.v09893, maskMove9), (EN.Certificate.SharedKeys.v12663, maskMove10), (EN.Certificate.SharedKeys.v11036, maskMove11), (EN.Certificate.SharedKeys.v13432, maskMove12), (EN.Certificate.SharedKeys.v13478, maskMove13), (EN.Certificate.SharedKeys.v13681, maskMove14), (EN.Certificate.SharedKeys.v13983, maskMove15), (EN.Certificate.SharedKeys.v14259, maskMove16)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowMaskMovesOK pattern11 sizeOK11 1 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-1925595) 67108864, #[(⟨5, 187, 0, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 3, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 695, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 955, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1783, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02083, maskMove17), (EN.Certificate.SharedKeys.v05379, maskMove94), (EN.Certificate.SharedKeys.v06479, maskMove93), (EN.Certificate.SharedKeys.v07525, maskMove3), (EN.Certificate.SharedKeys.v08934, maskMove4), (EN.Certificate.SharedKeys.v08725, maskMove20), (EN.Certificate.SharedKeys.v09236, maskMove21), (EN.Certificate.SharedKeys.v12035, maskMove7), (EN.Certificate.SharedKeys.v12154, maskMove8), (EN.Certificate.SharedKeys.v09998, maskMove28), (EN.Certificate.SharedKeys.v12684, maskMove29), (EN.Certificate.SharedKeys.v11036, maskMove11), (EN.Certificate.SharedKeys.v13432, maskMove12), (EN.Certificate.SharedKeys.v13532, maskMove24), (EN.Certificate.SharedKeys.v13735, maskMove25), (EN.Certificate.SharedKeys.v13983, maskMove15), (EN.Certificate.SharedKeys.v14259, maskMove16)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowMaskMovesOK pattern12 sizeOK12 2 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨187, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-2103271) 33554432, #[(⟨5, 187, 0, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 758, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 766, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1789, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5879, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02082, maskMove17), (EN.Certificate.SharedKeys.v05840, maskMove18), (EN.Certificate.SharedKeys.v06681, maskMove19), (EN.Certificate.SharedKeys.v08676, maskMove5), (EN.Certificate.SharedKeys.v09196, maskMove6), (EN.Certificate.SharedKeys.v08725, maskMove20), (EN.Certificate.SharedKeys.v09236, maskMove21), (EN.Certificate.SharedKeys.v12035, maskMove7), (EN.Certificate.SharedKeys.v12154, maskMove8), (EN.Certificate.SharedKeys.v12765, maskMove22), (EN.Certificate.SharedKeys.v12893, maskMove23), (EN.Certificate.SharedKeys.v13478, maskMove13), (EN.Certificate.SharedKeys.v13681, maskMove14), (EN.Certificate.SharedKeys.v13532, maskMove24), (EN.Certificate.SharedKeys.v13735, maskMove25), (EN.Certificate.SharedKeys.v13983, maskMove15), (EN.Certificate.SharedKeys.v14259, maskMove16)]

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
  replayPatternAt 3 ⟨187, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-343281) 33554432, #[(⟨5, 187, 0, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 187, 0, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 1780, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5911, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2013, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6007, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6014, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02081, maskMove17), (EN.Certificate.SharedKeys.v08559, maskMove26), (EN.Certificate.SharedKeys.v12347, maskMove27), (EN.Certificate.SharedKeys.v09893, maskMove9), (EN.Certificate.SharedKeys.v12663, maskMove10), (EN.Certificate.SharedKeys.v09998, maskMove28), (EN.Certificate.SharedKeys.v12684, maskMove29), (EN.Certificate.SharedKeys.v11036, maskMove11), (EN.Certificate.SharedKeys.v13432, maskMove12), (EN.Certificate.SharedKeys.v12765, maskMove22), (EN.Certificate.SharedKeys.v12893, maskMove23), (EN.Certificate.SharedKeys.v13478, maskMove13), (EN.Certificate.SharedKeys.v13681, maskMove14), (EN.Certificate.SharedKeys.v13532, maskMove24), (EN.Certificate.SharedKeys.v13735, maskMove25), (EN.Certificate.SharedKeys.v13983, maskMove15), (EN.Certificate.SharedKeys.v14259, maskMove16)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowMaskMovesOK pattern14 sizeOK14 4 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨635, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-2113041) 67108864, #[(⟨6, 635, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 635, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2299, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6647, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2558, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39415, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39479, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39671, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39549, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40503, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40699, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40703, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04577, maskMove30), (EN.Certificate.SharedKeys.v16154, maskMove31), (EN.Certificate.SharedKeys.v16582, maskMove32), (EN.Certificate.SharedKeys.v16589, maskMove33), (EN.Certificate.SharedKeys.v17826, maskMove34), (EN.Certificate.SharedKeys.v16619, maskMove35), (EN.Certificate.SharedKeys.v17869, maskMove36), (EN.Certificate.SharedKeys.v17875, maskMove37), (EN.Certificate.SharedKeys.v21595, maskMove38), (EN.Certificate.SharedKeys.v21709, maskMove39), (EN.Certificate.SharedKeys.v22283, maskMove40), (EN.Certificate.SharedKeys.v22291, maskMove41), (EN.Certificate.SharedKeys.v22853, maskMove42), (EN.Certificate.SharedKeys.v22367, maskMove43), (EN.Certificate.SharedKeys.v23023, maskMove44), (EN.Certificate.SharedKeys.v23032, maskMove45), (EN.Certificate.SharedKeys.v23381, maskMove46), (EN.Certificate.SharedKeys.v21717, maskMove47), (EN.Certificate.SharedKeys.v22284, maskMove48), (EN.Certificate.SharedKeys.v22292, maskMove49), (EN.Certificate.SharedKeys.v22854, maskMove50), (EN.Certificate.SharedKeys.v22368, maskMove51), (EN.Certificate.SharedKeys.v23024, maskMove52), (EN.Certificate.SharedKeys.v23033, maskMove53), (EN.Certificate.SharedKeys.v23382, maskMove54), (EN.Certificate.SharedKeys.v23555, maskMove55), (EN.Certificate.SharedKeys.v23739, maskMove56), (EN.Certificate.SharedKeys.v23746, maskMove57), (EN.Certificate.SharedKeys.v23939, maskMove58), (EN.Certificate.SharedKeys.v23812, maskMove59), (EN.Certificate.SharedKeys.v23991, maskMove60), (EN.Certificate.SharedKeys.v23999, maskMove61), (EN.Certificate.SharedKeys.v24086, maskMove62)]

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

end EN.Certificate.ReplayDegreeRows.Rows03504
end
