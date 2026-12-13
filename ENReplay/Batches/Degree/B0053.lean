module
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayMaskMoves
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P005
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
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCompact.Counts3Part000
public import ENReplay.Keys.P001
public import ENReplay.Keys.P002
public import ENReplay.Keys.P003
public import ENReplay.Keys.P004
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows03392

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
  source := 2665
  destination := 694
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 2681
  destination := 762
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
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
  source := 10857
  destination := 1780
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 10873
  destination := 1788
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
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
  source := 19049
  destination := 1881
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 19065
  destination := 5941
  witness := ⟨#[2, 1, 0, 5, 4, 3], #[2, 1, 0, 5, 4, 3]⟩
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
  source := 27241
  destination := 5948
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 27257
  destination := 5949
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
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
  source := 8809
  destination := 694
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 8825
  destination := 762
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 9065
  destination := 923
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 9081
  destination := 1781
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 25193
  destination := 1881
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 25209
  destination := 5941
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 25449
  destination := 1885
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 25465
  destination := 5943
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 17001
  destination := 760
  witness := ⟨#[4, 1, 2, 3, 0, 5], #[4, 1, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 17017
  destination := 5907
  witness := ⟨#[2, 0, 1, 5, 3, 4], #[1, 2, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 17257
  destination := 926
  witness := ⟨#[4, 0, 2, 3, 1, 5], #[1, 4, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 17273
  destination := 5911
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 633
  destination := 633
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 2297
  destination := 2297
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 3321
  destination := 2553
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 18681
  destination := 2554
  witness := ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 19705
  destination := 6645
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 133369
  destination := 2554
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 134393
  destination := 6645
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 149753
  destination := 6652
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 150777
  destination := 39411
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 526585
  destination := 39475
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 527609
  destination := 39539
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 542969
  destination := 39541
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 543993
  destination := 39667
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 657657
  destination := 39541
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 658681
  destination := 39667
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 674041
  destination := 39673
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 675065
  destination := 39923
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1050873
  destination := 39475
  witness := ⟨#[0, 2, 3, 4, 6, 1, 5], #[0, 5, 1, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1051897
  destination := 39539
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1067257
  destination := 39541
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1068281
  destination := 39667
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1181945
  destination := 39541
  witness := ⟨#[0, 3, 4, 2, 6, 5, 1], #[0, 6, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1182969
  destination := 39667
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1198329
  destination := 39673
  witness := ⟨#[0, 4, 2, 3, 6, 5, 1], #[0, 6, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1199353
  destination := 39923
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1575161
  destination := 40499
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1576185
  destination := 40563
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1591545
  destination := 40565
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1592569
  destination := 40567
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1706233
  destination := 40565
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1707257
  destination := 40567
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1722617
  destination := 40573
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1723641
  destination := 40575
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 3289
  destination := 2545
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 19673
  destination := 6641
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 134361
  destination := 6641
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 150745
  destination := 39409
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 527577
  destination := 39538
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 543961
  destination := 39666
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 658649
  destination := 39666
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 675033
  destination := 39922
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1051865
  destination := 39538
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1068249
  destination := 39666
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1182937
  destination := 39666
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1199321
  destination := 39922
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1576153
  destination := 40562
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1592537
  destination := 40566
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1707225
  destination := 40566
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1723609
  destination := 40574
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 18649
  destination := 2546
  witness := ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 149721
  destination := 6644
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 542937
  destination := 39540
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 674009
  destination := 39672
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 1067225
  destination := 39540
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 1198297
  destination := 39672
  witness := ⟨#[0, 4, 2, 3, 6, 5, 1], #[0, 6, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 1591513
  destination := 40564
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1722585
  destination := 40572
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 133337
  destination := 2546
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 657625
  destination := 39540
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1181913
  destination := 39540
  witness := ⟨#[0, 3, 4, 2, 6, 5, 1], #[0, 6, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 1706201
  destination := 40564
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 526553
  destination := 39459
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 1575129
  destination := 40498
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 1050841
  destination := 39459
  witness := ⟨#[0, 2, 3, 4, 6, 1, 5], #[0, 5, 1, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 889
  destination := 761
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 17017
  destination := 5907
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 25209
  destination := 5941
  witness := ⟨#[2, 1, 5, 0, 4, 3], #[3, 1, 0, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 873
  destination := 663
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 3
  source := 185
  destination := 185
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 25193
  destination := 1881
  witness := ⟨#[3, 1, 5, 0, 2, 4], #[3, 1, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (501759) 16777216, #[(⟨5, 185, 3, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 3, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 694, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5941, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 0, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5948, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 8, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 8, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01935, maskMove0), (EN.Certificate.SharedKeys.v05099, maskMove1), (EN.Certificate.SharedKeys.v06311, maskMove2), (EN.Certificate.SharedKeys.v07126, maskMove3), (EN.Certificate.SharedKeys.v08774, maskMove4), (EN.Certificate.SharedKeys.v08588, maskMove5), (EN.Certificate.SharedKeys.v09141, maskMove6), (EN.Certificate.SharedKeys.v11975, maskMove7), (EN.Certificate.SharedKeys.v12078, maskMove8), (EN.Certificate.SharedKeys.v09530, maskMove9), (EN.Certificate.SharedKeys.v12542, maskMove10), (EN.Certificate.SharedKeys.v09850, maskMove11), (EN.Certificate.SharedKeys.v12642, maskMove12), (EN.Certificate.SharedKeys.v12774, maskMove13), (EN.Certificate.SharedKeys.v12996, maskMove14), (EN.Certificate.SharedKeys.v13083, maskMove15), (EN.Certificate.SharedKeys.v13355, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowMaskMovesOK pattern0 sizeOK0 2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-1771321) 67108864, #[(⟨5, 185, 3, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 3, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 7, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 4, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 4, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 4, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5948, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 8, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 8, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01934, maskMove0), (EN.Certificate.SharedKeys.v05204, maskMove17), (EN.Certificate.SharedKeys.v06332, maskMove18), (EN.Certificate.SharedKeys.v07186, maskMove19), (EN.Certificate.SharedKeys.v08788, maskMove20), (EN.Certificate.SharedKeys.v08588, maskMove5), (EN.Certificate.SharedKeys.v09141, maskMove6), (EN.Certificate.SharedKeys.v11975, maskMove7), (EN.Certificate.SharedKeys.v12078, maskMove8), (EN.Certificate.SharedKeys.v09595, maskMove21), (EN.Certificate.SharedKeys.v12584, maskMove22), (EN.Certificate.SharedKeys.v09976, maskMove23), (EN.Certificate.SharedKeys.v12731, maskMove24), (EN.Certificate.SharedKeys.v12774, maskMove13), (EN.Certificate.SharedKeys.v12996, maskMove14), (EN.Certificate.SharedKeys.v13083, maskMove15), (EN.Certificate.SharedKeys.v13355, maskMove16)]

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
  replayPatternAt 3 ⟨185, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-2346211) 16777216, #[(⟨5, 185, 3, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 3, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 760, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5907, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5911, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5941, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 0, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 4, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 4, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 4, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 4, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5948, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 8, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 8, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01933, maskMove0), (EN.Certificate.SharedKeys.v05982, maskMove25), (EN.Certificate.SharedKeys.v12312, maskMove26), (EN.Certificate.SharedKeys.v07235, maskMove27), (EN.Certificate.SharedKeys.v12369, maskMove28), (EN.Certificate.SharedKeys.v09530, maskMove9), (EN.Certificate.SharedKeys.v12542, maskMove10), (EN.Certificate.SharedKeys.v09850, maskMove11), (EN.Certificate.SharedKeys.v12642, maskMove12), (EN.Certificate.SharedKeys.v09595, maskMove21), (EN.Certificate.SharedKeys.v12584, maskMove22), (EN.Certificate.SharedKeys.v09976, maskMove23), (EN.Certificate.SharedKeys.v12731, maskMove24), (EN.Certificate.SharedKeys.v12774, maskMove13), (EN.Certificate.SharedKeys.v12996, maskMove14), (EN.Certificate.SharedKeys.v13083, maskMove15), (EN.Certificate.SharedKeys.v13355, maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowMaskMovesOK pattern2 sizeOK2 4 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨633, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-5575895) 67108864, #[(⟨6, 633, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2297, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04531, maskMove29), (EN.Certificate.SharedKeys.v16146, maskMove30), (EN.Certificate.SharedKeys.v16540, maskMove31), (EN.Certificate.SharedKeys.v16565, maskMove32), (EN.Certificate.SharedKeys.v17803, maskMove33), (EN.Certificate.SharedKeys.v16568, maskMove34), (EN.Certificate.SharedKeys.v17805, maskMove35), (EN.Certificate.SharedKeys.v17860, maskMove36), (EN.Certificate.SharedKeys.v21582, maskMove37), (EN.Certificate.SharedKeys.v21690, maskMove38), (EN.Certificate.SharedKeys.v22127, maskMove39), (EN.Certificate.SharedKeys.v22202, maskMove40), (EN.Certificate.SharedKeys.v22778, maskMove41), (EN.Certificate.SharedKeys.v22204, maskMove42), (EN.Certificate.SharedKeys.v22779, maskMove43), (EN.Certificate.SharedKeys.v22936, maskMove44), (EN.Certificate.SharedKeys.v23302, maskMove45), (EN.Certificate.SharedKeys.v21699, maskMove46), (EN.Certificate.SharedKeys.v22132, maskMove47), (EN.Certificate.SharedKeys.v22208, maskMove48), (EN.Certificate.SharedKeys.v22785, maskMove49), (EN.Certificate.SharedKeys.v22210, maskMove50), (EN.Certificate.SharedKeys.v22786, maskMove51), (EN.Certificate.SharedKeys.v22941, maskMove52), (EN.Certificate.SharedKeys.v23308, maskMove53), (EN.Certificate.SharedKeys.v23516, maskMove54), (EN.Certificate.SharedKeys.v23642, maskMove55), (EN.Certificate.SharedKeys.v23682, maskMove56), (EN.Certificate.SharedKeys.v23767, maskMove57), (EN.Certificate.SharedKeys.v23684, maskMove58), (EN.Certificate.SharedKeys.v23768, maskMove59), (EN.Certificate.SharedKeys.v23831, maskMove60), (EN.Certificate.SharedKeys.v23907, maskMove61)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowMaskMovesOK pattern3 sizeOK3 0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨633, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-992893) 67108864, #[(⟨6, 633, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39409, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40562, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04530, maskMove29), (EN.Certificate.SharedKeys.v16405, maskMove62), (EN.Certificate.SharedKeys.v16540, maskMove31), (EN.Certificate.SharedKeys.v17739, maskMove63), (EN.Certificate.SharedKeys.v17803, maskMove33), (EN.Certificate.SharedKeys.v17740, maskMove64), (EN.Certificate.SharedKeys.v17805, maskMove35), (EN.Certificate.SharedKeys.v21564, maskMove65), (EN.Certificate.SharedKeys.v21582, maskMove37), (EN.Certificate.SharedKeys.v22090, maskMove66), (EN.Certificate.SharedKeys.v22127, maskMove39), (EN.Certificate.SharedKeys.v22723, maskMove67), (EN.Certificate.SharedKeys.v22778, maskMove41), (EN.Certificate.SharedKeys.v22724, maskMove68), (EN.Certificate.SharedKeys.v22779, maskMove43), (EN.Certificate.SharedKeys.v23254, maskMove69), (EN.Certificate.SharedKeys.v23302, maskMove45), (EN.Certificate.SharedKeys.v22095, maskMove70), (EN.Certificate.SharedKeys.v22132, maskMove47), (EN.Certificate.SharedKeys.v22730, maskMove71), (EN.Certificate.SharedKeys.v22785, maskMove49), (EN.Certificate.SharedKeys.v22731, maskMove72), (EN.Certificate.SharedKeys.v22786, maskMove51), (EN.Certificate.SharedKeys.v23260, maskMove73), (EN.Certificate.SharedKeys.v23308, maskMove53), (EN.Certificate.SharedKeys.v23621, maskMove74), (EN.Certificate.SharedKeys.v23642, maskMove55), (EN.Certificate.SharedKeys.v23719, maskMove75), (EN.Certificate.SharedKeys.v23767, maskMove57), (EN.Certificate.SharedKeys.v23720, maskMove76), (EN.Certificate.SharedKeys.v23768, maskMove59), (EN.Certificate.SharedKeys.v23865, maskMove77), (EN.Certificate.SharedKeys.v23907, maskMove61)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowMaskMovesOK pattern4 sizeOK4 1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨633, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-2844525) 67108864, #[(⟨6, 633, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2546, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39409, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04529, maskMove29), (EN.Certificate.SharedKeys.v16423, maskMove78), (EN.Certificate.SharedKeys.v16565, maskMove32), (EN.Certificate.SharedKeys.v17739, maskMove63), (EN.Certificate.SharedKeys.v17803, maskMove33), (EN.Certificate.SharedKeys.v17775, maskMove79), (EN.Certificate.SharedKeys.v17860, maskMove36), (EN.Certificate.SharedKeys.v21564, maskMove65), (EN.Certificate.SharedKeys.v21582, maskMove37), (EN.Certificate.SharedKeys.v22157, maskMove80), (EN.Certificate.SharedKeys.v22202, maskMove40), (EN.Certificate.SharedKeys.v22723, maskMove67), (EN.Certificate.SharedKeys.v22778, maskMove41), (EN.Certificate.SharedKeys.v22897, maskMove81), (EN.Certificate.SharedKeys.v22936, maskMove44), (EN.Certificate.SharedKeys.v23254, maskMove69), (EN.Certificate.SharedKeys.v23302, maskMove45), (EN.Certificate.SharedKeys.v22163, maskMove82), (EN.Certificate.SharedKeys.v22208, maskMove48), (EN.Certificate.SharedKeys.v22730, maskMove71), (EN.Certificate.SharedKeys.v22785, maskMove49), (EN.Certificate.SharedKeys.v22902, maskMove83), (EN.Certificate.SharedKeys.v22941, maskMove52), (EN.Certificate.SharedKeys.v23260, maskMove73), (EN.Certificate.SharedKeys.v23308, maskMove53), (EN.Certificate.SharedKeys.v23659, maskMove84), (EN.Certificate.SharedKeys.v23682, maskMove56), (EN.Certificate.SharedKeys.v23719, maskMove75), (EN.Certificate.SharedKeys.v23767, maskMove57), (EN.Certificate.SharedKeys.v23797, maskMove85), (EN.Certificate.SharedKeys.v23831, maskMove60), (EN.Certificate.SharedKeys.v23865, maskMove77), (EN.Certificate.SharedKeys.v23907, maskMove61)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowMaskMovesOK pattern5 sizeOK5 2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨633, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-739885) 67108864, #[(⟨6, 633, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 3, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2546, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39409, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04528, maskMove29), (EN.Certificate.SharedKeys.v16426, maskMove86), (EN.Certificate.SharedKeys.v16568, maskMove34), (EN.Certificate.SharedKeys.v17740, maskMove64), (EN.Certificate.SharedKeys.v17805, maskMove35), (EN.Certificate.SharedKeys.v17775, maskMove79), (EN.Certificate.SharedKeys.v17860, maskMove36), (EN.Certificate.SharedKeys.v21564, maskMove65), (EN.Certificate.SharedKeys.v21582, maskMove37), (EN.Certificate.SharedKeys.v22159, maskMove87), (EN.Certificate.SharedKeys.v22204, maskMove42), (EN.Certificate.SharedKeys.v22724, maskMove68), (EN.Certificate.SharedKeys.v22779, maskMove43), (EN.Certificate.SharedKeys.v22897, maskMove81), (EN.Certificate.SharedKeys.v22936, maskMove44), (EN.Certificate.SharedKeys.v23254, maskMove69), (EN.Certificate.SharedKeys.v23302, maskMove45), (EN.Certificate.SharedKeys.v22165, maskMove88), (EN.Certificate.SharedKeys.v22210, maskMove50), (EN.Certificate.SharedKeys.v22731, maskMove72), (EN.Certificate.SharedKeys.v22786, maskMove51), (EN.Certificate.SharedKeys.v22902, maskMove83), (EN.Certificate.SharedKeys.v22941, maskMove52), (EN.Certificate.SharedKeys.v23260, maskMove73), (EN.Certificate.SharedKeys.v23308, maskMove53), (EN.Certificate.SharedKeys.v23661, maskMove89), (EN.Certificate.SharedKeys.v23684, maskMove58), (EN.Certificate.SharedKeys.v23720, maskMove76), (EN.Certificate.SharedKeys.v23768, maskMove59), (EN.Certificate.SharedKeys.v23797, maskMove85), (EN.Certificate.SharedKeys.v23831, maskMove60), (EN.Certificate.SharedKeys.v23865, maskMove77), (EN.Certificate.SharedKeys.v23907, maskMove61)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowMaskMovesOK pattern6 sizeOK6 3 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨633, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-1403005) 8388608, #[(⟨6, 633, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39459, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40562, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04527, maskMove29), (EN.Certificate.SharedKeys.v21625, maskMove90), (EN.Certificate.SharedKeys.v21690, maskMove38), (EN.Certificate.SharedKeys.v22090, maskMove66), (EN.Certificate.SharedKeys.v22127, maskMove39), (EN.Certificate.SharedKeys.v22157, maskMove80), (EN.Certificate.SharedKeys.v22202, maskMove40), (EN.Certificate.SharedKeys.v22723, maskMove67), (EN.Certificate.SharedKeys.v22778, maskMove41), (EN.Certificate.SharedKeys.v22159, maskMove87), (EN.Certificate.SharedKeys.v22204, maskMove42), (EN.Certificate.SharedKeys.v22724, maskMove68), (EN.Certificate.SharedKeys.v22779, maskMove43), (EN.Certificate.SharedKeys.v22897, maskMove81), (EN.Certificate.SharedKeys.v22936, maskMove44), (EN.Certificate.SharedKeys.v23254, maskMove69), (EN.Certificate.SharedKeys.v23302, maskMove45), (EN.Certificate.SharedKeys.v23491, maskMove91), (EN.Certificate.SharedKeys.v23516, maskMove54), (EN.Certificate.SharedKeys.v23621, maskMove74), (EN.Certificate.SharedKeys.v23642, maskMove55), (EN.Certificate.SharedKeys.v23659, maskMove84), (EN.Certificate.SharedKeys.v23682, maskMove56), (EN.Certificate.SharedKeys.v23719, maskMove75), (EN.Certificate.SharedKeys.v23767, maskMove57), (EN.Certificate.SharedKeys.v23661, maskMove89), (EN.Certificate.SharedKeys.v23684, maskMove58), (EN.Certificate.SharedKeys.v23720, maskMove76), (EN.Certificate.SharedKeys.v23768, maskMove59), (EN.Certificate.SharedKeys.v23797, maskMove85), (EN.Certificate.SharedKeys.v23831, maskMove60), (EN.Certificate.SharedKeys.v23865, maskMove77), (EN.Certificate.SharedKeys.v23907, maskMove61)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowMaskMovesOK pattern7 sizeOK7 4 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨633, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-1076141) 8388608, #[(⟨6, 633, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39459, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40562, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04526, maskMove29), (EN.Certificate.SharedKeys.v21634, maskMove92), (EN.Certificate.SharedKeys.v21699, maskMove46), (EN.Certificate.SharedKeys.v22095, maskMove70), (EN.Certificate.SharedKeys.v22132, maskMove47), (EN.Certificate.SharedKeys.v22163, maskMove82), (EN.Certificate.SharedKeys.v22208, maskMove48), (EN.Certificate.SharedKeys.v22730, maskMove71), (EN.Certificate.SharedKeys.v22785, maskMove49), (EN.Certificate.SharedKeys.v22165, maskMove88), (EN.Certificate.SharedKeys.v22210, maskMove50), (EN.Certificate.SharedKeys.v22731, maskMove72), (EN.Certificate.SharedKeys.v22786, maskMove51), (EN.Certificate.SharedKeys.v22902, maskMove83), (EN.Certificate.SharedKeys.v22941, maskMove52), (EN.Certificate.SharedKeys.v23260, maskMove73), (EN.Certificate.SharedKeys.v23308, maskMove53), (EN.Certificate.SharedKeys.v23491, maskMove91), (EN.Certificate.SharedKeys.v23516, maskMove54), (EN.Certificate.SharedKeys.v23621, maskMove74), (EN.Certificate.SharedKeys.v23642, maskMove55), (EN.Certificate.SharedKeys.v23659, maskMove84), (EN.Certificate.SharedKeys.v23682, maskMove56), (EN.Certificate.SharedKeys.v23719, maskMove75), (EN.Certificate.SharedKeys.v23767, maskMove57), (EN.Certificate.SharedKeys.v23661, maskMove89), (EN.Certificate.SharedKeys.v23684, maskMove58), (EN.Certificate.SharedKeys.v23720, maskMove76), (EN.Certificate.SharedKeys.v23768, maskMove59), (EN.Certificate.SharedKeys.v23797, maskMove85), (EN.Certificate.SharedKeys.v23831, maskMove60), (EN.Certificate.SharedKeys.v23865, maskMove77), (EN.Certificate.SharedKeys.v23907, maskMove61)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowMaskMovesOK pattern8 sizeOK8 5 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-4376103) 67108864, #[(⟨5, 185, 3, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 3, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1781, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1788, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 5943, 8, 12, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 5949, 8, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01953, maskMove0), (EN.Certificate.SharedKeys.v04537, maskMove29), (EN.Certificate.SharedKeys.v06161, maskMove93), (EN.Certificate.SharedKeys.v06318, maskMove2), (EN.Certificate.SharedKeys.v08802, maskMove4), (EN.Certificate.SharedKeys.v06318, maskMove18), (EN.Certificate.SharedKeys.v08802, maskMove20), (EN.Certificate.SharedKeys.v09134, maskMove6), (EN.Certificate.SharedKeys.v12083, maskMove8), (EN.Certificate.SharedKeys.v12318, maskMove94), (EN.Certificate.SharedKeys.v12421, maskMove28), (EN.Certificate.SharedKeys.v12581, maskMove10), (EN.Certificate.SharedKeys.v12744, maskMove12), (EN.Certificate.SharedKeys.v12581, maskMove95), (EN.Certificate.SharedKeys.v12744, maskMove24), (EN.Certificate.SharedKeys.v13002, maskMove14), (EN.Certificate.SharedKeys.v13361, maskMove16)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowMaskMovesOK pattern9 sizeOK9 0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-3642785) 67108864, #[(⟨5, 185, 3, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 3, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 663, 7, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 7, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1781, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5873, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5911, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 10, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5943, 8, 12, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 5950, 8, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 8, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01952, maskMove0), (EN.Certificate.SharedKeys.v04844, maskMove96), (EN.Certificate.SharedKeys.v06161, maskMove93), (EN.Certificate.SharedKeys.v07206, maskMove3), (EN.Certificate.SharedKeys.v08802, maskMove4), (EN.Certificate.SharedKeys.v07206, maskMove19), (EN.Certificate.SharedKeys.v08802, maskMove20), (EN.Certificate.SharedKeys.v11981, maskMove7), (EN.Certificate.SharedKeys.v12083, maskMove8), (EN.Certificate.SharedKeys.v07288, maskMove27), (EN.Certificate.SharedKeys.v12421, maskMove28), (EN.Certificate.SharedKeys.v10025, maskMove11), (EN.Certificate.SharedKeys.v12744, maskMove12), (EN.Certificate.SharedKeys.v10025, maskMove23), (EN.Certificate.SharedKeys.v12744, maskMove24), (EN.Certificate.SharedKeys.v13132, maskMove15), (EN.Certificate.SharedKeys.v13361, maskMove16)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowMaskMovesOK pattern10 sizeOK10 1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-1075651) 33554432, #[(⟨5, 185, 3, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 3, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 7, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5941, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 8, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5948, 8, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 8, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 8, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 8, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01951, maskMove97), (EN.Certificate.SharedKeys.v05134, maskMove1), (EN.Certificate.SharedKeys.v06318, maskMove2), (EN.Certificate.SharedKeys.v07206, maskMove3), (EN.Certificate.SharedKeys.v08802, maskMove4), (EN.Certificate.SharedKeys.v08581, maskMove5), (EN.Certificate.SharedKeys.v09134, maskMove6), (EN.Certificate.SharedKeys.v11981, maskMove7), (EN.Certificate.SharedKeys.v12083, maskMove8), (EN.Certificate.SharedKeys.v09589, maskMove9), (EN.Certificate.SharedKeys.v12581, maskMove10), (EN.Certificate.SharedKeys.v10025, maskMove11), (EN.Certificate.SharedKeys.v12744, maskMove12), (EN.Certificate.SharedKeys.v12823, maskMove13), (EN.Certificate.SharedKeys.v13002, maskMove14), (EN.Certificate.SharedKeys.v13132, maskMove15), (EN.Certificate.SharedKeys.v13361, maskMove16)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowMaskMovesOK pattern11 sizeOK11 2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-1075651) 33554432, #[(⟨5, 185, 3, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 3, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 7, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 4, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5941, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 8, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 8, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5948, 8, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 8, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 8, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 8, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 4), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-419947) 16777216, #[(⟨5, 185, 3, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 3, 7, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 760, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5907, 0, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5911, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 5941, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1885, 8, 10, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5943, 8, 12, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 5948, 8, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 8, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 8, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 8, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01950, maskMove0), (EN.Certificate.SharedKeys.v05995, maskMove25), (EN.Certificate.SharedKeys.v12318, maskMove94), (EN.Certificate.SharedKeys.v07288, maskMove27), (EN.Certificate.SharedKeys.v12421, maskMove28), (EN.Certificate.SharedKeys.v09589, maskMove9), (EN.Certificate.SharedKeys.v12581, maskMove10), (EN.Certificate.SharedKeys.v10025, maskMove11), (EN.Certificate.SharedKeys.v12744, maskMove12), (EN.Certificate.SharedKeys.v09589, maskMove98), (EN.Certificate.SharedKeys.v12581, maskMove95), (EN.Certificate.SharedKeys.v10025, maskMove23), (EN.Certificate.SharedKeys.v12744, maskMove24), (EN.Certificate.SharedKeys.v12823, maskMove13), (EN.Certificate.SharedKeys.v13002, maskMove14), (EN.Certificate.SharedKeys.v13132, maskMove15), (EN.Certificate.SharedKeys.v13361, maskMove16)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowMaskMovesOK pattern13 sizeOK13 4 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨633, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-700513) 67108864, #[(⟨6, 633, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2297, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6645, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6652, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39667, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39673, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39667, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39673, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40567, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40573, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04537, maskMove29), (EN.Certificate.SharedKeys.v16147, maskMove30), (EN.Certificate.SharedKeys.v16542, maskMove31), (EN.Certificate.SharedKeys.v16566, maskMove32), (EN.Certificate.SharedKeys.v17807, maskMove33), (EN.Certificate.SharedKeys.v16566, maskMove34), (EN.Certificate.SharedKeys.v17807, maskMove35), (EN.Certificate.SharedKeys.v17859, maskMove36), (EN.Certificate.SharedKeys.v21583, maskMove37), (EN.Certificate.SharedKeys.v21691, maskMove38), (EN.Certificate.SharedKeys.v22128, maskMove39), (EN.Certificate.SharedKeys.v22203, maskMove40), (EN.Certificate.SharedKeys.v22780, maskMove41), (EN.Certificate.SharedKeys.v22203, maskMove42), (EN.Certificate.SharedKeys.v22780, maskMove43), (EN.Certificate.SharedKeys.v22935, maskMove44), (EN.Certificate.SharedKeys.v23303, maskMove45), (EN.Certificate.SharedKeys.v21700, maskMove46), (EN.Certificate.SharedKeys.v22133, maskMove47), (EN.Certificate.SharedKeys.v22209, maskMove48), (EN.Certificate.SharedKeys.v22787, maskMove49), (EN.Certificate.SharedKeys.v22209, maskMove50), (EN.Certificate.SharedKeys.v22787, maskMove51), (EN.Certificate.SharedKeys.v22940, maskMove52), (EN.Certificate.SharedKeys.v23309, maskMove53), (EN.Certificate.SharedKeys.v23517, maskMove54), (EN.Certificate.SharedKeys.v23643, maskMove55), (EN.Certificate.SharedKeys.v23683, maskMove56), (EN.Certificate.SharedKeys.v23769, maskMove57), (EN.Certificate.SharedKeys.v23683, maskMove58), (EN.Certificate.SharedKeys.v23769, maskMove59), (EN.Certificate.SharedKeys.v23832, maskMove60), (EN.Certificate.SharedKeys.v23908, maskMove61)]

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
  replayPatternAt 4 ⟨633, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (719643) 33554432, #[(⟨6, 633, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6645, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39409, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39667, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39922, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39667, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39922, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40562, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40567, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40574, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04536, maskMove29), (EN.Certificate.SharedKeys.v16407, maskMove62), (EN.Certificate.SharedKeys.v16542, maskMove31), (EN.Certificate.SharedKeys.v17741, maskMove63), (EN.Certificate.SharedKeys.v17807, maskMove33), (EN.Certificate.SharedKeys.v17741, maskMove64), (EN.Certificate.SharedKeys.v17807, maskMove35), (EN.Certificate.SharedKeys.v21565, maskMove65), (EN.Certificate.SharedKeys.v21583, maskMove37), (EN.Certificate.SharedKeys.v22091, maskMove66), (EN.Certificate.SharedKeys.v22128, maskMove39), (EN.Certificate.SharedKeys.v22725, maskMove67), (EN.Certificate.SharedKeys.v22780, maskMove41), (EN.Certificate.SharedKeys.v22725, maskMove68), (EN.Certificate.SharedKeys.v22780, maskMove43), (EN.Certificate.SharedKeys.v23255, maskMove69), (EN.Certificate.SharedKeys.v23303, maskMove45), (EN.Certificate.SharedKeys.v22096, maskMove70), (EN.Certificate.SharedKeys.v22133, maskMove47), (EN.Certificate.SharedKeys.v22732, maskMove71), (EN.Certificate.SharedKeys.v22787, maskMove49), (EN.Certificate.SharedKeys.v22732, maskMove72), (EN.Certificate.SharedKeys.v22787, maskMove51), (EN.Certificate.SharedKeys.v23261, maskMove73), (EN.Certificate.SharedKeys.v23309, maskMove53), (EN.Certificate.SharedKeys.v23622, maskMove74), (EN.Certificate.SharedKeys.v23643, maskMove55), (EN.Certificate.SharedKeys.v23721, maskMove75), (EN.Certificate.SharedKeys.v23769, maskMove57), (EN.Certificate.SharedKeys.v23721, maskMove76), (EN.Certificate.SharedKeys.v23769, maskMove59), (EN.Certificate.SharedKeys.v23866, maskMove77), (EN.Certificate.SharedKeys.v23908, maskMove61)]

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

end EN.Certificate.ReplayDegreeRows.Rows03392
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03408

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 4
  source := 633
  destination := 633
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 5
  source := 18649
  destination := 2546
  witness := ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 18681
  destination := 2554
  witness := ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 19673
  destination := 6641
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 19705
  destination := 6645
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 149721
  destination := 6644
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 149753
  destination := 6652
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 150745
  destination := 39409
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 150777
  destination := 39411
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 542937
  destination := 39540
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 542969
  destination := 39541
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 543961
  destination := 39666
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 543993
  destination := 39667
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 674009
  destination := 39672
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 674041
  destination := 39673
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 675033
  destination := 39922
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 675065
  destination := 39923
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1067225
  destination := 39540
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1067257
  destination := 39541
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1068249
  destination := 39666
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1068281
  destination := 39667
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1198297
  destination := 39672
  witness := ⟨#[0, 4, 2, 3, 6, 5, 1], #[0, 6, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1198329
  destination := 39673
  witness := ⟨#[0, 4, 2, 3, 6, 5, 1], #[0, 6, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1199321
  destination := 39922
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1199353
  destination := 39923
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1591513
  destination := 40564
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1591545
  destination := 40565
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1592537
  destination := 40566
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1592569
  destination := 40567
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1722585
  destination := 40572
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1722617
  destination := 40573
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1723609
  destination := 40574
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1723641
  destination := 40575
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 4
  source := 633
  destination := 633
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 526553
  destination := 39459
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 526585
  destination := 39475
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 527577
  destination := 39538
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 527609
  destination := 39539
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 657625
  destination := 39540
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 657657
  destination := 39541
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 658649
  destination := 39666
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 658681
  destination := 39667
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1575129
  destination := 40498
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1575161
  destination := 40499
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1576153
  destination := 40562
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1576185
  destination := 40563
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1706201
  destination := 40564
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1706233
  destination := 40565
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1707225
  destination := 40566
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1707257
  destination := 40567
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1050841
  destination := 39459
  witness := ⟨#[0, 2, 3, 4, 6, 1, 5], #[0, 5, 1, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1050873
  destination := 39475
  witness := ⟨#[0, 2, 3, 4, 6, 1, 5], #[0, 5, 1, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1051865
  destination := 39538
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1051897
  destination := 39539
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1181913
  destination := 39540
  witness := ⟨#[0, 3, 4, 2, 6, 5, 1], #[0, 6, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1181945
  destination := 39541
  witness := ⟨#[0, 3, 4, 2, 6, 5, 1], #[0, 6, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1182937
  destination := 39666
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1182969
  destination := 39667
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 1
  source := 7
  destination := 7
  witness := ⟨#[0, 1, 2], #[0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 2
  source := 27
  destination := 15
  witness := ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 2
  source := 59
  destination := 31
  witness := ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 2
  source := 47
  destination := 31
  witness := ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 2
  source := 43
  destination := 15
  witness := ⟨#[1, 2, 0, 3], #[2, 0, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 3
  source := 535
  destination := 185
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 3
  source := 543
  destination := 207
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 3
  source := 599
  destination := 221
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 3
  source := 607
  destination := 223
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 3
  source := 791
  destination := 221
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 3
  source := 799
  destination := 223
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 3
  source := 855
  destination := 254
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 3
  source := 863
  destination := 255
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 3
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 3
  source := 95
  destination := 63
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 3
  source := 287
  destination := 63
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 3
  source := 351
  destination := 191
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 3
  source := 87
  destination := 59
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 3
  source := 343
  destination := 187
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 3
  source := 279
  destination := 59
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 3
  source := 185
  destination := 185
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 889
  destination := 761
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 2681
  destination := 762
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 2937
  destination := 1781
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 8825
  destination := 762
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 9081
  destination := 1781
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 10873
  destination := 1788
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 11129
  destination := 5875
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 17017
  destination := 5907
  witness := ⟨#[2, 0, 1, 5, 3, 4], #[1, 2, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 17273
  destination := 5911
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 19065
  destination := 5941
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 19321
  destination := 5943
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 25209
  destination := 5941
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 25465
  destination := 5943
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 27257
  destination := 5949
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 27513
  destination := 5951
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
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
  source := 2921
  destination := 923
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 4
  source := 9065
  destination := 923
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 4
  source := 11113
  destination := 5873
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 4
  source := 17257
  destination := 926
  witness := ⟨#[5, 0, 2, 3, 1, 4], #[1, 4, 2, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 4
  source := 19305
  destination := 1885
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 4
  source := 25449
  destination := 1885
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 4
  source := 27497
  destination := 5950
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 4
  source := 2665
  destination := 694
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 4
  source := 10857
  destination := 1780
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 4
  source := 19049
  destination := 1881
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 4
  source := 27241
  destination := 5948
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 4
  source := 8809
  destination := 694
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 4
  source := 25193
  destination := 1881
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 4
  source := 17001
  destination := 760
  witness := ⟨#[4, 1, 2, 3, 0, 5], #[4, 1, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨633, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-1157089) 67108864, #[(⟨6, 633, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2546, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39409, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04535, maskMove0), (EN.Certificate.SharedKeys.v16424, maskMove1), (EN.Certificate.SharedKeys.v16566, maskMove2), (EN.Certificate.SharedKeys.v17741, maskMove3), (EN.Certificate.SharedKeys.v17807, maskMove4), (EN.Certificate.SharedKeys.v17774, maskMove5), (EN.Certificate.SharedKeys.v17859, maskMove6), (EN.Certificate.SharedKeys.v21565, maskMove7), (EN.Certificate.SharedKeys.v21583, maskMove8), (EN.Certificate.SharedKeys.v22158, maskMove9), (EN.Certificate.SharedKeys.v22203, maskMove10), (EN.Certificate.SharedKeys.v22725, maskMove11), (EN.Certificate.SharedKeys.v22780, maskMove12), (EN.Certificate.SharedKeys.v22896, maskMove13), (EN.Certificate.SharedKeys.v22935, maskMove14), (EN.Certificate.SharedKeys.v23255, maskMove15), (EN.Certificate.SharedKeys.v23303, maskMove16), (EN.Certificate.SharedKeys.v22164, maskMove17), (EN.Certificate.SharedKeys.v22209, maskMove18), (EN.Certificate.SharedKeys.v22732, maskMove19), (EN.Certificate.SharedKeys.v22787, maskMove20), (EN.Certificate.SharedKeys.v22901, maskMove21), (EN.Certificate.SharedKeys.v22940, maskMove22), (EN.Certificate.SharedKeys.v23261, maskMove23), (EN.Certificate.SharedKeys.v23309, maskMove24), (EN.Certificate.SharedKeys.v23660, maskMove25), (EN.Certificate.SharedKeys.v23683, maskMove26), (EN.Certificate.SharedKeys.v23721, maskMove27), (EN.Certificate.SharedKeys.v23769, maskMove28), (EN.Certificate.SharedKeys.v23798, maskMove29), (EN.Certificate.SharedKeys.v23832, maskMove30), (EN.Certificate.SharedKeys.v23866, maskMove31), (EN.Certificate.SharedKeys.v23908, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowMaskMovesOK pattern0 sizeOK0 2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-1157089) 67108864, #[(⟨6, 633, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2546, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39409, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨633, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-987991) 67108864, #[(⟨6, 633, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39459, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39541, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39666, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39667, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39672, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40562, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40565, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40566, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40567, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40572, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04534, maskMove33), (EN.Certificate.SharedKeys.v21626, maskMove34), (EN.Certificate.SharedKeys.v21691, maskMove35), (EN.Certificate.SharedKeys.v22091, maskMove36), (EN.Certificate.SharedKeys.v22128, maskMove37), (EN.Certificate.SharedKeys.v22158, maskMove9), (EN.Certificate.SharedKeys.v22203, maskMove10), (EN.Certificate.SharedKeys.v22725, maskMove11), (EN.Certificate.SharedKeys.v22780, maskMove12), (EN.Certificate.SharedKeys.v22158, maskMove38), (EN.Certificate.SharedKeys.v22203, maskMove39), (EN.Certificate.SharedKeys.v22725, maskMove40), (EN.Certificate.SharedKeys.v22780, maskMove41), (EN.Certificate.SharedKeys.v22896, maskMove13), (EN.Certificate.SharedKeys.v22935, maskMove14), (EN.Certificate.SharedKeys.v23255, maskMove15), (EN.Certificate.SharedKeys.v23303, maskMove16), (EN.Certificate.SharedKeys.v23492, maskMove42), (EN.Certificate.SharedKeys.v23517, maskMove43), (EN.Certificate.SharedKeys.v23622, maskMove44), (EN.Certificate.SharedKeys.v23643, maskMove45), (EN.Certificate.SharedKeys.v23660, maskMove25), (EN.Certificate.SharedKeys.v23683, maskMove26), (EN.Certificate.SharedKeys.v23721, maskMove27), (EN.Certificate.SharedKeys.v23769, maskMove28), (EN.Certificate.SharedKeys.v23660, maskMove46), (EN.Certificate.SharedKeys.v23683, maskMove47), (EN.Certificate.SharedKeys.v23721, maskMove48), (EN.Certificate.SharedKeys.v23769, maskMove49), (EN.Certificate.SharedKeys.v23798, maskMove29), (EN.Certificate.SharedKeys.v23832, maskMove30), (EN.Certificate.SharedKeys.v23866, maskMove31), (EN.Certificate.SharedKeys.v23908, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowMaskMovesOK pattern2 sizeOK2 4 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨633, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (299279) 33554432, #[(⟨6, 633, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39459, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39541, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39666, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39667, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39672, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40562, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40565, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40566, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40567, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40572, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04533, maskMove33), (EN.Certificate.SharedKeys.v21635, maskMove50), (EN.Certificate.SharedKeys.v21700, maskMove51), (EN.Certificate.SharedKeys.v22096, maskMove52), (EN.Certificate.SharedKeys.v22133, maskMove53), (EN.Certificate.SharedKeys.v22164, maskMove17), (EN.Certificate.SharedKeys.v22209, maskMove18), (EN.Certificate.SharedKeys.v22732, maskMove19), (EN.Certificate.SharedKeys.v22787, maskMove20), (EN.Certificate.SharedKeys.v22164, maskMove54), (EN.Certificate.SharedKeys.v22209, maskMove55), (EN.Certificate.SharedKeys.v22732, maskMove56), (EN.Certificate.SharedKeys.v22787, maskMove57), (EN.Certificate.SharedKeys.v22901, maskMove21), (EN.Certificate.SharedKeys.v22940, maskMove22), (EN.Certificate.SharedKeys.v23261, maskMove23), (EN.Certificate.SharedKeys.v23309, maskMove24), (EN.Certificate.SharedKeys.v23492, maskMove42), (EN.Certificate.SharedKeys.v23517, maskMove43), (EN.Certificate.SharedKeys.v23622, maskMove44), (EN.Certificate.SharedKeys.v23643, maskMove45), (EN.Certificate.SharedKeys.v23660, maskMove25), (EN.Certificate.SharedKeys.v23683, maskMove26), (EN.Certificate.SharedKeys.v23721, maskMove27), (EN.Certificate.SharedKeys.v23769, maskMove28), (EN.Certificate.SharedKeys.v23660, maskMove46), (EN.Certificate.SharedKeys.v23683, maskMove47), (EN.Certificate.SharedKeys.v23721, maskMove48), (EN.Certificate.SharedKeys.v23769, maskMove49), (EN.Certificate.SharedKeys.v23798, maskMove29), (EN.Certificate.SharedKeys.v23832, maskMove30), (EN.Certificate.SharedKeys.v23866, maskMove31), (EN.Certificate.SharedKeys.v23908, maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowMaskMovesOK pattern3 sizeOK3 5 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 1), #[0, 1, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-8362567) 67108864, #[(⟨3, 7, 0, 0, #[0, 1, 0]⟩, 1), (⟨3, 7, 0, 0, #[0, 2, 0]⟩, -1), (⟨4, 15, 0, 0, #[1, 0, 0, 0]⟩, -1), (⟨4, 31, 0, 0, #[0, 1, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 0, 0]⟩, -1), (⟨4, 63, 0, 0, #[0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00078, maskMove58), (EN.Certificate.SharedKeys.v00289, maskMove59), (EN.Certificate.SharedKeys.v00530, maskMove60), (EN.Certificate.SharedKeys.v00595, maskMove61), (EN.Certificate.SharedKeys.v00683, maskMove62)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowMaskMovesOK pattern4 sizeOK4 1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 1), #[0, 1, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-4861317) 67108864, #[(⟨3, 7, 0, 0, #[0, 1, 0]⟩, 1), (⟨3, 7, 0, 0, #[1, 1, 0]⟩, -1), (⟨4, 15, 0, 0, #[0, 1, 0, 0]⟩, -1), (⟨4, 31, 0, 0, #[0, 1, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 1, 0]⟩, -1), (⟨4, 63, 0, 0, #[0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00084, maskMove58), (EN.Certificate.SharedKeys.v00279, maskMove63), (EN.Certificate.SharedKeys.v00530, maskMove60), (EN.Certificate.SharedKeys.v00579, maskMove64), (EN.Certificate.SharedKeys.v00683, maskMove62)]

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
  replayPatternAt 1 ⟨7, (0, 1), (0, 1), #[0, 1, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-3084933) 67108864, #[(⟨3, 7, 0, 0, #[0, 1, 0]⟩, 1), (⟨3, 7, 0, 0, #[0, 1, 1]⟩, -1), (⟨4, 15, 3, 3, #[0, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 1, #[1, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 1, #[0, 0, 1, 0]⟩, -1), (⟨4, 63, 0, 0, #[0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00075, maskMove58), (EN.Certificate.SharedKeys.v00450, maskMove65), (EN.Certificate.SharedKeys.v00579, maskMove64), (EN.Certificate.SharedKeys.v00595, maskMove61), (EN.Certificate.SharedKeys.v00683, maskMove62)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 1), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-416809) 33554432, #[(⟨4, 15, 0, 0, #[0, 0, 0, 2]⟩, 1), (⟨4, 15, 0, 0, #[0, 0, 0, 3]⟩, -1), (⟨5, 185, 4, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 0, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 221, 0, 0, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00272, maskMove63), (EN.Certificate.SharedKeys.v01974, maskMove66), (EN.Certificate.SharedKeys.v02425, maskMove67), (EN.Certificate.SharedKeys.v02557, maskMove68), (EN.Certificate.SharedKeys.v02790, maskMove69), (EN.Certificate.SharedKeys.v02722, maskMove70), (EN.Certificate.SharedKeys.v02926, maskMove71), (EN.Certificate.SharedKeys.v03091, maskMove72), (EN.Certificate.SharedKeys.v03337, maskMove73)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 1), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-91119) 8388608, #[(⟨4, 15, 0, 0, #[0, 0, 0, 2]⟩, 1), (⟨4, 15, 0, 0, #[1, 0, 0, 2]⟩, -1), (⟨5, 31, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 207, 0, 0, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 63, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 191, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00291, maskMove63), (EN.Certificate.SharedKeys.v00878, maskMove74), (EN.Certificate.SharedKeys.v01448, maskMove75), (EN.Certificate.SharedKeys.v01522, maskMove76), (EN.Certificate.SharedKeys.v02278, maskMove77), (EN.Certificate.SharedKeys.v02425, maskMove67), (EN.Certificate.SharedKeys.v02790, maskMove69), (EN.Certificate.SharedKeys.v02926, maskMove71), (EN.Certificate.SharedKeys.v03337, maskMove73)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowMaskMovesOK pattern8 sizeOK8 0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 1), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-251037) 16777216, #[(⟨4, 15, 0, 0, #[0, 0, 0, 2]⟩, 1), (⟨4, 15, 0, 0, #[0, 1, 0, 2]⟩, -1), (⟨5, 59, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 221, 0, 0, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 63, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 0, 0, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 191, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00281, maskMove63), (EN.Certificate.SharedKeys.v01109, maskMove78), (EN.Certificate.SharedKeys.v01448, maskMove75), (EN.Certificate.SharedKeys.v02030, maskMove79), (EN.Certificate.SharedKeys.v02278, maskMove77), (EN.Certificate.SharedKeys.v02557, maskMove68), (EN.Certificate.SharedKeys.v02790, maskMove69), (EN.Certificate.SharedKeys.v03091, maskMove72), (EN.Certificate.SharedKeys.v03337, maskMove73)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowMaskMovesOK pattern9 sizeOK9 1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 1), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-128291) 33554432, #[(⟨4, 15, 0, 0, #[0, 0, 0, 2]⟩, 1), (⟨4, 15, 0, 0, #[0, 0, 1, 2]⟩, -1), (⟨5, 59, 1, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 221, 3, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 63, 1, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 2, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 187, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 254, 1, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 191, 0, 0, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 1, 1, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00275, maskMove63), (EN.Certificate.SharedKeys.v01164, maskMove80), (EN.Certificate.SharedKeys.v01522, maskMove76), (EN.Certificate.SharedKeys.v02030, maskMove79), (EN.Certificate.SharedKeys.v02278, maskMove77), (EN.Certificate.SharedKeys.v02722, maskMove70), (EN.Certificate.SharedKeys.v02926, maskMove71), (EN.Certificate.SharedKeys.v03091, maskMove72), (EN.Certificate.SharedKeys.v03337, maskMove73)]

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
  replayPatternAt 3 ⟨185, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-2682649) 67108864, #[(⟨5, 185, 4, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 4, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5941, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5941, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01974, maskMove81), (EN.Certificate.SharedKeys.v04543, maskMove33), (EN.Certificate.SharedKeys.v06168, maskMove82), (EN.Certificate.SharedKeys.v06339, maskMove83), (EN.Certificate.SharedKeys.v08809, maskMove84), (EN.Certificate.SharedKeys.v06402, maskMove85), (EN.Certificate.SharedKeys.v08872, maskMove86), (EN.Certificate.SharedKeys.v09160, maskMove87), (EN.Certificate.SharedKeys.v12107, maskMove88), (EN.Certificate.SharedKeys.v12289, maskMove89), (EN.Certificate.SharedKeys.v12338, maskMove90), (EN.Certificate.SharedKeys.v12519, maskMove91), (EN.Certificate.SharedKeys.v12589, maskMove92), (EN.Certificate.SharedKeys.v12569, maskMove93), (EN.Certificate.SharedKeys.v12713, maskMove94), (EN.Certificate.SharedKeys.v13009, maskMove95), (EN.Certificate.SharedKeys.v13368, maskMove96)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowMaskMovesOK pattern11 sizeOK11 0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨185, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (170357) 67108864, #[(⟨5, 185, 4, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 4, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 663, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5911, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01973, maskMove81), (EN.Certificate.SharedKeys.v04787, maskMove97), (EN.Certificate.SharedKeys.v06168, maskMove82), (EN.Certificate.SharedKeys.v07100, maskMove98), (EN.Certificate.SharedKeys.v08809, maskMove84), (EN.Certificate.SharedKeys.v07159, maskMove99), (EN.Certificate.SharedKeys.v08872, maskMove86), (EN.Certificate.SharedKeys.v11987, maskMove100), (EN.Certificate.SharedKeys.v12107, maskMove88), (EN.Certificate.SharedKeys.v07216, maskMove101), (EN.Certificate.SharedKeys.v12338, maskMove90), (EN.Certificate.SharedKeys.v09801, maskMove102), (EN.Certificate.SharedKeys.v12589, maskMove92), (EN.Certificate.SharedKeys.v09948, maskMove103), (EN.Certificate.SharedKeys.v12713, maskMove94), (EN.Certificate.SharedKeys.v13056, maskMove104), (EN.Certificate.SharedKeys.v13368, maskMove96)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowMaskMovesOK pattern12 sizeOK12 1 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨185, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (1678899) 67108864, #[(⟨5, 185, 4, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 4, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 694, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5948, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01972, maskMove81), (EN.Certificate.SharedKeys.v05071, maskMove105), (EN.Certificate.SharedKeys.v06339, maskMove83), (EN.Certificate.SharedKeys.v07100, maskMove98), (EN.Certificate.SharedKeys.v08809, maskMove84), (EN.Certificate.SharedKeys.v08622, maskMove106), (EN.Certificate.SharedKeys.v09160, maskMove87), (EN.Certificate.SharedKeys.v11987, maskMove100), (EN.Certificate.SharedKeys.v12107, maskMove88), (EN.Certificate.SharedKeys.v09510, maskMove107), (EN.Certificate.SharedKeys.v12519, maskMove91), (EN.Certificate.SharedKeys.v09801, maskMove102), (EN.Certificate.SharedKeys.v12589, maskMove92), (EN.Certificate.SharedKeys.v12747, maskMove108), (EN.Certificate.SharedKeys.v13009, maskMove95), (EN.Certificate.SharedKeys.v13056, maskMove104), (EN.Certificate.SharedKeys.v13368, maskMove96)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowMaskMovesOK pattern13 sizeOK13 2 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨185, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (40297) 33554432, #[(⟨5, 185, 4, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 4, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 6, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5948, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01971, maskMove81), (EN.Certificate.SharedKeys.v05211, maskMove109), (EN.Certificate.SharedKeys.v06402, maskMove85), (EN.Certificate.SharedKeys.v07159, maskMove99), (EN.Certificate.SharedKeys.v08872, maskMove86), (EN.Certificate.SharedKeys.v08622, maskMove106), (EN.Certificate.SharedKeys.v09160, maskMove87), (EN.Certificate.SharedKeys.v11987, maskMove100), (EN.Certificate.SharedKeys.v12107, maskMove88), (EN.Certificate.SharedKeys.v09576, maskMove110), (EN.Certificate.SharedKeys.v12569, maskMove93), (EN.Certificate.SharedKeys.v09948, maskMove103), (EN.Certificate.SharedKeys.v12713, maskMove94), (EN.Certificate.SharedKeys.v12747, maskMove108), (EN.Certificate.SharedKeys.v13009, maskMove95), (EN.Certificate.SharedKeys.v13056, maskMove104), (EN.Certificate.SharedKeys.v13368, maskMove96)]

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
  replayPatternAt 3 ⟨185, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-949903) 67108864, #[(⟨5, 185, 4, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 4, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 760, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5907, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5911, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5948, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01970, maskMove81), (EN.Certificate.SharedKeys.v06026, maskMove111), (EN.Certificate.SharedKeys.v12289, maskMove89), (EN.Certificate.SharedKeys.v07216, maskMove101), (EN.Certificate.SharedKeys.v12338, maskMove90), (EN.Certificate.SharedKeys.v09510, maskMove107), (EN.Certificate.SharedKeys.v12519, maskMove91), (EN.Certificate.SharedKeys.v09801, maskMove102), (EN.Certificate.SharedKeys.v12589, maskMove92), (EN.Certificate.SharedKeys.v09576, maskMove110), (EN.Certificate.SharedKeys.v12569, maskMove93), (EN.Certificate.SharedKeys.v09948, maskMove103), (EN.Certificate.SharedKeys.v12713, maskMove94), (EN.Certificate.SharedKeys.v12747, maskMove108), (EN.Certificate.SharedKeys.v13009, maskMove95), (EN.Certificate.SharedKeys.v13056, maskMove104), (EN.Certificate.SharedKeys.v13368, maskMove96)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowMaskMovesOK pattern15 sizeOK15 4 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 4 row15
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

end EN.Certificate.ReplayDegreeRows.Rows03408
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03424

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 4
  source := 633
  destination := 633
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 5
  source := 2297
  destination := 2297
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 3321
  destination := 2553
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 18681
  destination := 2554
  witness := ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 19705
  destination := 6645
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 133369
  destination := 2554
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 134393
  destination := 6645
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 149753
  destination := 6652
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 150777
  destination := 39411
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 526585
  destination := 39475
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 527609
  destination := 39539
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 542969
  destination := 39541
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 543993
  destination := 39667
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 657657
  destination := 39541
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 658681
  destination := 39667
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 674041
  destination := 39673
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 675065
  destination := 39923
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1050873
  destination := 39475
  witness := ⟨#[0, 2, 3, 4, 6, 1, 5], #[0, 5, 1, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1051897
  destination := 39539
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1067257
  destination := 39541
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1068281
  destination := 39667
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1181945
  destination := 39541
  witness := ⟨#[0, 3, 4, 2, 6, 5, 1], #[0, 6, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1182969
  destination := 39667
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1198329
  destination := 39673
  witness := ⟨#[0, 4, 2, 3, 6, 5, 1], #[0, 6, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1199353
  destination := 39923
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1575161
  destination := 40499
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1576185
  destination := 40563
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1591545
  destination := 40565
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1592569
  destination := 40567
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1706233
  destination := 40565
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1707257
  destination := 40567
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1722617
  destination := 40573
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1723641
  destination := 40575
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 3289
  destination := 2545
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 19673
  destination := 6641
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 134361
  destination := 6641
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 150745
  destination := 39409
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 527577
  destination := 39538
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 543961
  destination := 39666
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 658649
  destination := 39666
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 675033
  destination := 39922
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1051865
  destination := 39538
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1068249
  destination := 39666
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1182937
  destination := 39666
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1199321
  destination := 39922
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1576153
  destination := 40562
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1592537
  destination := 40566
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1707225
  destination := 40566
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1723609
  destination := 40574
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 18649
  destination := 2546
  witness := ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 149721
  destination := 6644
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 542937
  destination := 39540
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 674009
  destination := 39672
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1067225
  destination := 39540
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1198297
  destination := 39672
  witness := ⟨#[0, 4, 2, 3, 6, 5, 1], #[0, 6, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1591513
  destination := 40564
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1722585
  destination := 40572
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 133337
  destination := 2546
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 657625
  destination := 39540
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1181913
  destination := 39540
  witness := ⟨#[0, 3, 4, 2, 6, 5, 1], #[0, 6, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1706201
  destination := 40564
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 633
  destination := 633
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 526553
  destination := 39459
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1575129
  destination := 40498
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 1
  source := 7
  destination := 7
  witness := ⟨#[0, 1, 2], #[0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 2
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 2
  source := 47
  destination := 31
  witness := ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 1
  source := 7
  destination := 7
  witness := ⟨#[0, 2, 1], #[0, 2, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 2
  source := 27
  destination := 15
  witness := ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 2
  source := 59
  destination := 31
  witness := ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 3
  source := 535
  destination := 185
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 3
  source := 543
  destination := 207
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 3
  source := 599
  destination := 221
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 3
  source := 607
  destination := 223
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 3
  source := 791
  destination := 221
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 3
  source := 799
  destination := 223
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 3
  source := 855
  destination := 254
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 3
  source := 863
  destination := 255
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 3
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 3
  source := 95
  destination := 63
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 3
  source := 287
  destination := 63
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 3
  source := 351
  destination := 191
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 3
  source := 87
  destination := 59
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 3
  source := 343
  destination := 187
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 3
  source := 185
  destination := 185
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 889
  destination := 761
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 2681
  destination := 762
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 2937
  destination := 1781
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 8825
  destination := 762
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 9081
  destination := 1781
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 10873
  destination := 1788
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 11129
  destination := 5875
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 17017
  destination := 5907
  witness := ⟨#[2, 0, 1, 5, 3, 4], #[1, 2, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 17273
  destination := 5911
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 19065
  destination := 5941
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 19321
  destination := 5943
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 4
  source := 25209
  destination := 5941
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 4
  source := 25465
  destination := 5943
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 4
  source := 27257
  destination := 5949
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 4
  source := 27513
  destination := 5951
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 4
  source := 873
  destination := 663
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 4
  source := 2921
  destination := 923
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 4
  source := 9065
  destination := 923
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 4
  source := 11113
  destination := 5873
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 4
  source := 17257
  destination := 926
  witness := ⟨#[5, 0, 2, 3, 1, 4], #[1, 4, 2, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 4
  source := 19305
  destination := 1885
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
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
  source := 27497
  destination := 5950
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 3
  source := 185
  destination := 185
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 4
  source := 2665
  destination := 694
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 4
  source := 10857
  destination := 1780
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 4
  source := 19049
  destination := 1881
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove115 : CheckedMaskMove where
  level := 4
  source := 27241
  destination := 5948
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨633, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-2553349) 67108864, #[(⟨6, 633, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2297, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39539, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39541, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39667, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39541, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39667, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39673, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39923, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40499, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04543, maskMove0), (EN.Certificate.SharedKeys.v16148, maskMove1), (EN.Certificate.SharedKeys.v16543, maskMove2), (EN.Certificate.SharedKeys.v16569, maskMove3), (EN.Certificate.SharedKeys.v17808, maskMove4), (EN.Certificate.SharedKeys.v16578, maskMove5), (EN.Certificate.SharedKeys.v17817, maskMove6), (EN.Certificate.SharedKeys.v17863, maskMove7), (EN.Certificate.SharedKeys.v21587, maskMove8), (EN.Certificate.SharedKeys.v21704, maskMove9), (EN.Certificate.SharedKeys.v22141, maskMove10), (EN.Certificate.SharedKeys.v22220, maskMove11), (EN.Certificate.SharedKeys.v22803, maskMove12), (EN.Certificate.SharedKeys.v22225, maskMove13), (EN.Certificate.SharedKeys.v22806, maskMove14), (EN.Certificate.SharedKeys.v22953, maskMove15), (EN.Certificate.SharedKeys.v23324, maskMove16), (EN.Certificate.SharedKeys.v21704, maskMove17), (EN.Certificate.SharedKeys.v22141, maskMove18), (EN.Certificate.SharedKeys.v22220, maskMove19), (EN.Certificate.SharedKeys.v22803, maskMove20), (EN.Certificate.SharedKeys.v22225, maskMove21), (EN.Certificate.SharedKeys.v22806, maskMove22), (EN.Certificate.SharedKeys.v22953, maskMove23), (EN.Certificate.SharedKeys.v23324, maskMove24), (EN.Certificate.SharedKeys.v23522, maskMove25), (EN.Certificate.SharedKeys.v23644, maskMove26), (EN.Certificate.SharedKeys.v23685, maskMove27), (EN.Certificate.SharedKeys.v23770, maskMove28), (EN.Certificate.SharedKeys.v23687, maskMove29), (EN.Certificate.SharedKeys.v23773, maskMove30), (EN.Certificate.SharedKeys.v23833, maskMove31), (EN.Certificate.SharedKeys.v23909, maskMove32)]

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
  replayPatternAt 4 ⟨633, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (990217) 67108864, #[(⟨6, 633, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39409, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39539, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39666, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39667, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39666, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39667, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39922, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39923, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40562, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04542, maskMove0), (EN.Certificate.SharedKeys.v16408, maskMove33), (EN.Certificate.SharedKeys.v16543, maskMove2), (EN.Certificate.SharedKeys.v17742, maskMove34), (EN.Certificate.SharedKeys.v17808, maskMove4), (EN.Certificate.SharedKeys.v17745, maskMove35), (EN.Certificate.SharedKeys.v17817, maskMove6), (EN.Certificate.SharedKeys.v21566, maskMove36), (EN.Certificate.SharedKeys.v21587, maskMove8), (EN.Certificate.SharedKeys.v22104, maskMove37), (EN.Certificate.SharedKeys.v22141, maskMove10), (EN.Certificate.SharedKeys.v22748, maskMove38), (EN.Certificate.SharedKeys.v22803, maskMove12), (EN.Certificate.SharedKeys.v22751, maskMove39), (EN.Certificate.SharedKeys.v22806, maskMove14), (EN.Certificate.SharedKeys.v23276, maskMove40), (EN.Certificate.SharedKeys.v23324, maskMove16), (EN.Certificate.SharedKeys.v22104, maskMove41), (EN.Certificate.SharedKeys.v22141, maskMove18), (EN.Certificate.SharedKeys.v22748, maskMove42), (EN.Certificate.SharedKeys.v22803, maskMove20), (EN.Certificate.SharedKeys.v22751, maskMove43), (EN.Certificate.SharedKeys.v22806, maskMove22), (EN.Certificate.SharedKeys.v23276, maskMove44), (EN.Certificate.SharedKeys.v23324, maskMove24), (EN.Certificate.SharedKeys.v23623, maskMove45), (EN.Certificate.SharedKeys.v23644, maskMove26), (EN.Certificate.SharedKeys.v23722, maskMove46), (EN.Certificate.SharedKeys.v23770, maskMove28), (EN.Certificate.SharedKeys.v23725, maskMove47), (EN.Certificate.SharedKeys.v23773, maskMove30), (EN.Certificate.SharedKeys.v23867, maskMove48), (EN.Certificate.SharedKeys.v23909, maskMove32)]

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
  replayPatternAt 4 ⟨633, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-1674897) 33554432, #[(⟨6, 633, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2546, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39409, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39541, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39666, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39667, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39672, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39673, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39922, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39923, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40564, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04541, maskMove0), (EN.Certificate.SharedKeys.v16427, maskMove49), (EN.Certificate.SharedKeys.v16569, maskMove3), (EN.Certificate.SharedKeys.v17742, maskMove34), (EN.Certificate.SharedKeys.v17808, maskMove4), (EN.Certificate.SharedKeys.v17780, maskMove50), (EN.Certificate.SharedKeys.v17863, maskMove7), (EN.Certificate.SharedKeys.v21566, maskMove36), (EN.Certificate.SharedKeys.v21587, maskMove8), (EN.Certificate.SharedKeys.v22175, maskMove51), (EN.Certificate.SharedKeys.v22220, maskMove11), (EN.Certificate.SharedKeys.v22748, maskMove38), (EN.Certificate.SharedKeys.v22803, maskMove12), (EN.Certificate.SharedKeys.v22914, maskMove52), (EN.Certificate.SharedKeys.v22953, maskMove15), (EN.Certificate.SharedKeys.v23276, maskMove40), (EN.Certificate.SharedKeys.v23324, maskMove16), (EN.Certificate.SharedKeys.v22175, maskMove53), (EN.Certificate.SharedKeys.v22220, maskMove19), (EN.Certificate.SharedKeys.v22748, maskMove42), (EN.Certificate.SharedKeys.v22803, maskMove20), (EN.Certificate.SharedKeys.v22914, maskMove54), (EN.Certificate.SharedKeys.v22953, maskMove23), (EN.Certificate.SharedKeys.v23276, maskMove44), (EN.Certificate.SharedKeys.v23324, maskMove24), (EN.Certificate.SharedKeys.v23662, maskMove55), (EN.Certificate.SharedKeys.v23685, maskMove27), (EN.Certificate.SharedKeys.v23722, maskMove46), (EN.Certificate.SharedKeys.v23770, maskMove28), (EN.Certificate.SharedKeys.v23799, maskMove56), (EN.Certificate.SharedKeys.v23833, maskMove31), (EN.Certificate.SharedKeys.v23867, maskMove48), (EN.Certificate.SharedKeys.v23909, maskMove32)]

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
  replayPatternAt 4 ⟨633, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (40721) 67108864, #[(⟨6, 633, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2546, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39409, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39541, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39666, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39667, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39672, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39673, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39922, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39923, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40564, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04540, maskMove0), (EN.Certificate.SharedKeys.v16436, maskMove57), (EN.Certificate.SharedKeys.v16578, maskMove5), (EN.Certificate.SharedKeys.v17745, maskMove35), (EN.Certificate.SharedKeys.v17817, maskMove6), (EN.Certificate.SharedKeys.v17780, maskMove50), (EN.Certificate.SharedKeys.v17863, maskMove7), (EN.Certificate.SharedKeys.v21566, maskMove36), (EN.Certificate.SharedKeys.v21587, maskMove8), (EN.Certificate.SharedKeys.v22180, maskMove58), (EN.Certificate.SharedKeys.v22225, maskMove13), (EN.Certificate.SharedKeys.v22751, maskMove39), (EN.Certificate.SharedKeys.v22806, maskMove14), (EN.Certificate.SharedKeys.v22914, maskMove52), (EN.Certificate.SharedKeys.v22953, maskMove15), (EN.Certificate.SharedKeys.v23276, maskMove40), (EN.Certificate.SharedKeys.v23324, maskMove16), (EN.Certificate.SharedKeys.v22180, maskMove59), (EN.Certificate.SharedKeys.v22225, maskMove21), (EN.Certificate.SharedKeys.v22751, maskMove43), (EN.Certificate.SharedKeys.v22806, maskMove22), (EN.Certificate.SharedKeys.v22914, maskMove54), (EN.Certificate.SharedKeys.v22953, maskMove23), (EN.Certificate.SharedKeys.v23276, maskMove44), (EN.Certificate.SharedKeys.v23324, maskMove24), (EN.Certificate.SharedKeys.v23664, maskMove60), (EN.Certificate.SharedKeys.v23687, maskMove29), (EN.Certificate.SharedKeys.v23725, maskMove47), (EN.Certificate.SharedKeys.v23773, maskMove30), (EN.Certificate.SharedKeys.v23799, maskMove56), (EN.Certificate.SharedKeys.v23833, maskMove31), (EN.Certificate.SharedKeys.v23867, maskMove48), (EN.Certificate.SharedKeys.v23909, maskMove32)]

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
  replayPatternAt 4 ⟨633, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-3836659) 67108864, #[(⟨6, 633, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39459, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40562, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04539, maskMove61), (EN.Certificate.SharedKeys.v21639, maskMove62), (EN.Certificate.SharedKeys.v21704, maskMove9), (EN.Certificate.SharedKeys.v22104, maskMove37), (EN.Certificate.SharedKeys.v22141, maskMove10), (EN.Certificate.SharedKeys.v22175, maskMove51), (EN.Certificate.SharedKeys.v22220, maskMove11), (EN.Certificate.SharedKeys.v22748, maskMove38), (EN.Certificate.SharedKeys.v22803, maskMove12), (EN.Certificate.SharedKeys.v22180, maskMove58), (EN.Certificate.SharedKeys.v22225, maskMove13), (EN.Certificate.SharedKeys.v22751, maskMove39), (EN.Certificate.SharedKeys.v22806, maskMove14), (EN.Certificate.SharedKeys.v22914, maskMove52), (EN.Certificate.SharedKeys.v22953, maskMove15), (EN.Certificate.SharedKeys.v23276, maskMove40), (EN.Certificate.SharedKeys.v23324, maskMove16), (EN.Certificate.SharedKeys.v23497, maskMove63), (EN.Certificate.SharedKeys.v23522, maskMove25), (EN.Certificate.SharedKeys.v23623, maskMove45), (EN.Certificate.SharedKeys.v23644, maskMove26), (EN.Certificate.SharedKeys.v23662, maskMove55), (EN.Certificate.SharedKeys.v23685, maskMove27), (EN.Certificate.SharedKeys.v23722, maskMove46), (EN.Certificate.SharedKeys.v23770, maskMove28), (EN.Certificate.SharedKeys.v23664, maskMove60), (EN.Certificate.SharedKeys.v23687, maskMove29), (EN.Certificate.SharedKeys.v23725, maskMove47), (EN.Certificate.SharedKeys.v23773, maskMove30), (EN.Certificate.SharedKeys.v23799, maskMove56), (EN.Certificate.SharedKeys.v23833, maskMove31), (EN.Certificate.SharedKeys.v23867, maskMove48), (EN.Certificate.SharedKeys.v23909, maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowMaskMovesOK pattern4 sizeOK4 4 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-3836659) 67108864, #[(⟨6, 633, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 5, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39459, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40562, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 2), #[1, 0, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-11029667) 67108864, #[(⟨3, 7, 0, 1, #[1, 0, 0]⟩, 1), (⟨3, 7, 0, 1, #[2, 0, 0]⟩, -1), (⟨4, 15, 0, 1, #[1, 0, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[1, 0, 0, 0]⟩, -2), (⟨4, 63, 0, 1, #[1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00106, maskMove64), (EN.Certificate.SharedKeys.v00317, maskMove65), (EN.Certificate.SharedKeys.v00560, maskMove66), (EN.Certificate.SharedKeys.v00560, maskMove67), (EN.Certificate.SharedKeys.v00706, maskMove68)]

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
  replayPatternAt 1 ⟨7, (0, 1), (0, 2), #[1, 0, 0]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-5548107) 67108864, #[(⟨3, 7, 0, 1, #[1, 0, 0]⟩, 1), (⟨3, 7, 0, 1, #[1, 0, 1]⟩, -1), (⟨4, 15, 0, 3, #[0, 1, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[1, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 3, #[0, 0, 1, 0]⟩, -1), (⟨4, 63, 0, 1, #[1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00101, maskMove69), (EN.Certificate.SharedKeys.v00373, maskMove70), (EN.Certificate.SharedKeys.v00560, maskMove66), (EN.Certificate.SharedKeys.v00638, maskMove71), (EN.Certificate.SharedKeys.v00706, maskMove68)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowMaskMovesOK pattern7 sizeOK7 1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-5548107) 67108864, #[(⟨3, 7, 0, 1, #[1, 0, 0]⟩, 1), (⟨3, 7, 0, 1, #[1, 0, 1]⟩, -1), (⟨4, 15, 0, 3, #[0, 1, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[1, 0, 0, 0]⟩, -1), (⟨4, 31, 1, 3, #[0, 0, 1, 0]⟩, -1), (⟨4, 63, 0, 1, #[1, 0, 0, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 2), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-4605677) 67108864, #[(⟨4, 15, 0, 1, #[0, 0, 0, 2]⟩, 1), (⟨4, 15, 0, 1, #[0, 0, 0, 3]⟩, -1), (⟨5, 185, 4, 5, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 221, 0, 3, #[0, 0, 0, 2, 0]⟩, -2), (⟨5, 223, 0, 3, #[0, 0, 0, 2, 0]⟩, -2), (⟨5, 254, 1, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 1, 2, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00307, maskMove65), (EN.Certificate.SharedKeys.v01990, maskMove72), (EN.Certificate.SharedKeys.v02454, maskMove73), (EN.Certificate.SharedKeys.v02591, maskMove74), (EN.Certificate.SharedKeys.v02845, maskMove75), (EN.Certificate.SharedKeys.v02591, maskMove76), (EN.Certificate.SharedKeys.v02845, maskMove77), (EN.Certificate.SharedKeys.v03112, maskMove78), (EN.Certificate.SharedKeys.v03358, maskMove79)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowMaskMovesOK pattern9 sizeOK9 3 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 2), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-497929) 16777216, #[(⟨4, 15, 0, 1, #[0, 0, 0, 2]⟩, 1), (⟨4, 15, 0, 1, #[1, 0, 0, 2]⟩, -1), (⟨5, 31, 0, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 207, 0, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 63, 0, 1, #[0, 0, 0, 0, 2]⟩, -2), (⟨5, 223, 0, 3, #[0, 0, 0, 2, 0]⟩, -2), (⟨5, 191, 0, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 1, 2, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00319, maskMove65), (EN.Certificate.SharedKeys.v00894, maskMove80), (EN.Certificate.SharedKeys.v01464, maskMove81), (EN.Certificate.SharedKeys.v01464, maskMove82), (EN.Certificate.SharedKeys.v02294, maskMove83), (EN.Certificate.SharedKeys.v02454, maskMove73), (EN.Certificate.SharedKeys.v02845, maskMove75), (EN.Certificate.SharedKeys.v02845, maskMove77), (EN.Certificate.SharedKeys.v03358, maskMove79)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 2), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (202599) 33554432, #[(⟨4, 15, 0, 1, #[0, 0, 0, 2]⟩, 1), (⟨4, 15, 0, 1, #[0, 0, 1, 2]⟩, -1), (⟨5, 59, 0, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 221, 0, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 63, 0, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 0, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 187, 0, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 254, 1, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 191, 0, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 1, 2, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00310, maskMove84), (EN.Certificate.SharedKeys.v01122, maskMove85), (EN.Certificate.SharedKeys.v01464, maskMove81), (EN.Certificate.SharedKeys.v02051, maskMove86), (EN.Certificate.SharedKeys.v02294, maskMove83), (EN.Certificate.SharedKeys.v02591, maskMove74), (EN.Certificate.SharedKeys.v02845, maskMove75), (EN.Certificate.SharedKeys.v03112, maskMove78), (EN.Certificate.SharedKeys.v03358, maskMove79)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowMaskMovesOK pattern11 sizeOK11 1 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (202599) 33554432, #[(⟨4, 15, 0, 1, #[0, 0, 0, 2]⟩, 1), (⟨4, 15, 0, 1, #[0, 0, 1, 2]⟩, -1), (⟨5, 59, 0, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 221, 0, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 63, 0, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 0, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 187, 0, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 254, 1, 2, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 191, 0, 1, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 1, 2, #[0, 0, 0, 0, 2]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨185, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-1265845) 33554432, #[(⟨5, 185, 4, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 4, 5, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1781, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1788, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5941, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 5943, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 5949, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01990, maskMove87), (EN.Certificate.SharedKeys.v04548, maskMove0), (EN.Certificate.SharedKeys.v06174, maskMove88), (EN.Certificate.SharedKeys.v06360, maskMove89), (EN.Certificate.SharedKeys.v08823, maskMove90), (EN.Certificate.SharedKeys.v06360, maskMove91), (EN.Certificate.SharedKeys.v08823, maskMove92), (EN.Certificate.SharedKeys.v09172, maskMove93), (EN.Certificate.SharedKeys.v12113, maskMove94), (EN.Certificate.SharedKeys.v12301, maskMove95), (EN.Certificate.SharedKeys.v12351, maskMove96), (EN.Certificate.SharedKeys.v12531, maskMove97), (EN.Certificate.SharedKeys.v12610, maskMove98), (EN.Certificate.SharedKeys.v12531, maskMove99), (EN.Certificate.SharedKeys.v12610, maskMove100), (EN.Certificate.SharedKeys.v13015, maskMove101), (EN.Certificate.SharedKeys.v13374, maskMove102)]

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
  replayPatternAt 3 ⟨185, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-154311) 67108864, #[(⟨5, 185, 4, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 4, 5, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 663, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1781, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5873, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5911, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5943, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 5950, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01989, maskMove87), (EN.Certificate.SharedKeys.v04793, maskMove103), (EN.Certificate.SharedKeys.v06174, maskMove88), (EN.Certificate.SharedKeys.v07113, maskMove104), (EN.Certificate.SharedKeys.v08823, maskMove90), (EN.Certificate.SharedKeys.v07113, maskMove105), (EN.Certificate.SharedKeys.v08823, maskMove92), (EN.Certificate.SharedKeys.v11993, maskMove106), (EN.Certificate.SharedKeys.v12113, maskMove94), (EN.Certificate.SharedKeys.v07222, maskMove107), (EN.Certificate.SharedKeys.v12351, maskMove96), (EN.Certificate.SharedKeys.v09822, maskMove108), (EN.Certificate.SharedKeys.v12610, maskMove98), (EN.Certificate.SharedKeys.v09822, maskMove109), (EN.Certificate.SharedKeys.v12610, maskMove100), (EN.Certificate.SharedKeys.v13063, maskMove110), (EN.Certificate.SharedKeys.v13374, maskMove102)]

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
  replayPatternAt 3 ⟨185, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (184759) 33554432, #[(⟨5, 185, 4, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 4, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5948, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01988, maskMove111), (EN.Certificate.SharedKeys.v05106, maskMove112), (EN.Certificate.SharedKeys.v06360, maskMove89), (EN.Certificate.SharedKeys.v07113, maskMove104), (EN.Certificate.SharedKeys.v08823, maskMove90), (EN.Certificate.SharedKeys.v08635, maskMove113), (EN.Certificate.SharedKeys.v09172, maskMove93), (EN.Certificate.SharedKeys.v11993, maskMove106), (EN.Certificate.SharedKeys.v12113, maskMove94), (EN.Certificate.SharedKeys.v09522, maskMove114), (EN.Certificate.SharedKeys.v12531, maskMove97), (EN.Certificate.SharedKeys.v09822, maskMove108), (EN.Certificate.SharedKeys.v12610, maskMove98), (EN.Certificate.SharedKeys.v12754, maskMove115), (EN.Certificate.SharedKeys.v13015, maskMove101), (EN.Certificate.SharedKeys.v13063, maskMove110), (EN.Certificate.SharedKeys.v13374, maskMove102)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowMaskMovesOK pattern15 sizeOK15 2 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 2 row15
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

end EN.Certificate.ReplayDegreeRows.Rows03424
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03440

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 3
  source := 185
  destination := 185
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 4
  source := 2665
  destination := 694
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 2681
  destination := 762
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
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
  source := 10857
  destination := 1780
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 10873
  destination := 1788
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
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
  source := 19049
  destination := 1881
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 19065
  destination := 5941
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
  source := 27241
  destination := 5948
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 27257
  destination := 5949
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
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
  level := 3
  source := 185
  destination := 185
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 17001
  destination := 760
  witness := ⟨#[4, 1, 2, 3, 0, 5], #[4, 1, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 17017
  destination := 5907
  witness := ⟨#[2, 0, 1, 5, 3, 4], #[1, 2, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 17257
  destination := 926
  witness := ⟨#[5, 0, 2, 3, 1, 4], #[1, 4, 2, 3, 5, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 17273
  destination := 5911
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 25193
  destination := 1881
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 25209
  destination := 5941
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 25449
  destination := 1885
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 25465
  destination := 5943
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 633
  destination := 633
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 2297
  destination := 2297
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 3321
  destination := 2553
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 18681
  destination := 2554
  witness := ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 19705
  destination := 6645
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 133369
  destination := 2554
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 134393
  destination := 6645
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 149753
  destination := 6652
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 150777
  destination := 39411
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 526585
  destination := 39475
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 527609
  destination := 39539
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 542969
  destination := 39541
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 543993
  destination := 39667
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 657657
  destination := 39541
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 658681
  destination := 39667
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 674041
  destination := 39673
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 675065
  destination := 39923
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1050873
  destination := 39475
  witness := ⟨#[0, 2, 3, 4, 6, 1, 5], #[0, 5, 1, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1051897
  destination := 39539
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1067257
  destination := 39541
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1068281
  destination := 39667
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1181945
  destination := 39541
  witness := ⟨#[0, 3, 4, 2, 6, 5, 1], #[0, 6, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1182969
  destination := 39667
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1198329
  destination := 39673
  witness := ⟨#[0, 4, 2, 3, 6, 5, 1], #[0, 6, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1199353
  destination := 39923
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1575161
  destination := 40499
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1576185
  destination := 40563
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1591545
  destination := 40565
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1592569
  destination := 40567
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1706233
  destination := 40565
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1707257
  destination := 40567
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1722617
  destination := 40573
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1723641
  destination := 40575
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 3289
  destination := 2545
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 19673
  destination := 6641
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 134361
  destination := 6641
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 150745
  destination := 39409
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 527577
  destination := 39538
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 543961
  destination := 39666
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 658649
  destination := 39666
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 675033
  destination := 39922
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 1051865
  destination := 39538
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 1068249
  destination := 39666
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 1182937
  destination := 39666
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1199321
  destination := 39922
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1576153
  destination := 40562
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1592537
  destination := 40566
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1707225
  destination := 40566
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1723609
  destination := 40574
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 633
  destination := 633
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 18649
  destination := 2546
  witness := ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 149721
  destination := 6644
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 542937
  destination := 39540
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 674009
  destination := 39672
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1067225
  destination := 39540
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 1198297
  destination := 39672
  witness := ⟨#[0, 4, 2, 3, 6, 5, 1], #[0, 6, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 1591513
  destination := 40564
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 1722585
  destination := 40572
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 633
  destination := 633
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 526553
  destination := 39459
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 657625
  destination := 39540
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1575129
  destination := 40498
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1706201
  destination := 40564
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 1
  source := 7
  destination := 7
  witness := ⟨#[0, 1, 2], #[0, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 2
  source := 43
  destination := 15
  witness := ⟨#[1, 2, 0, 3], #[2, 0, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 2
  source := 47
  destination := 31
  witness := ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 2
  source := 59
  destination := 31
  witness := ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 2
  source := 63
  destination := 63
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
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
  level := 2
  source := 27
  destination := 15
  witness := ⟨#[1, 0, 2, 3], #[1, 0, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 3
  source := 535
  destination := 185
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 3
  source := 543
  destination := 207
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 3
  source := 599
  destination := 221
  witness := ⟨#[1, 0, 4, 2, 3], #[1, 0, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 3
  source := 607
  destination := 223
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 3
  source := 791
  destination := 221
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 3
  source := 799
  destination := 223
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 3
  source := 855
  destination := 254
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 3
  source := 863
  destination := 255
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 3
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 3
  source := 95
  destination := 63
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 3
  source := 287
  destination := 63
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 3
  source := 351
  destination := 191
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 3
  source := 87
  destination := 59
  witness := ⟨#[1, 0, 2, 3, 4], #[1, 0, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 3
  source := 343
  destination := 187
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 3
  source := 279
  destination := 59
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 4
  source := 889
  destination := 761
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove113 : CheckedMaskMove where
  level := 4
  source := 8825
  destination := 762
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove114 : CheckedMaskMove where
  level := 4
  source := 9081
  destination := 1781
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove115 : CheckedMaskMove where
  level := 4
  source := 19065
  destination := 5941
  witness := ⟨#[2, 1, 0, 5, 4, 3], #[2, 1, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨185, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (184759) 33554432, #[(⟨5, 185, 4, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 4, 5, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 6, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5948, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01988, maskMove0), (EN.Certificate.SharedKeys.v05106, maskMove1), (EN.Certificate.SharedKeys.v06360, maskMove2), (EN.Certificate.SharedKeys.v07113, maskMove3), (EN.Certificate.SharedKeys.v08823, maskMove4), (EN.Certificate.SharedKeys.v08635, maskMove5), (EN.Certificate.SharedKeys.v09172, maskMove6), (EN.Certificate.SharedKeys.v11993, maskMove7), (EN.Certificate.SharedKeys.v12113, maskMove8), (EN.Certificate.SharedKeys.v09522, maskMove9), (EN.Certificate.SharedKeys.v12531, maskMove10), (EN.Certificate.SharedKeys.v09822, maskMove11), (EN.Certificate.SharedKeys.v12610, maskMove12), (EN.Certificate.SharedKeys.v12754, maskMove13), (EN.Certificate.SharedKeys.v13015, maskMove14), (EN.Certificate.SharedKeys.v13063, maskMove15), (EN.Certificate.SharedKeys.v13374, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowMaskMovesOK pattern0 sizeOK0 2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨185, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-176701) 4194304, #[(⟨5, 185, 4, 5, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 4, 5, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 760, 5, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5907, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5911, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5941, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1885, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5943, 0, 4, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 5948, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01987, maskMove17), (EN.Certificate.SharedKeys.v06033, maskMove18), (EN.Certificate.SharedKeys.v12301, maskMove19), (EN.Certificate.SharedKeys.v07222, maskMove20), (EN.Certificate.SharedKeys.v12351, maskMove21), (EN.Certificate.SharedKeys.v09522, maskMove9), (EN.Certificate.SharedKeys.v12531, maskMove10), (EN.Certificate.SharedKeys.v09822, maskMove11), (EN.Certificate.SharedKeys.v12610, maskMove12), (EN.Certificate.SharedKeys.v09522, maskMove22), (EN.Certificate.SharedKeys.v12531, maskMove23), (EN.Certificate.SharedKeys.v09822, maskMove24), (EN.Certificate.SharedKeys.v12610, maskMove25), (EN.Certificate.SharedKeys.v12754, maskMove13), (EN.Certificate.SharedKeys.v13015, maskMove14), (EN.Certificate.SharedKeys.v13063, maskMove15), (EN.Certificate.SharedKeys.v13374, maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowMaskMovesOK pattern1 sizeOK1 4 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨633, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-2952921) 33554432, #[(⟨6, 633, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2297, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6645, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6652, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39539, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39541, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39667, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39673, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39923, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40499, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40567, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40573, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04548, maskMove26), (EN.Certificate.SharedKeys.v16149, maskMove27), (EN.Certificate.SharedKeys.v16544, maskMove28), (EN.Certificate.SharedKeys.v16572, maskMove29), (EN.Certificate.SharedKeys.v17810, maskMove30), (EN.Certificate.SharedKeys.v16572, maskMove31), (EN.Certificate.SharedKeys.v17810, maskMove32), (EN.Certificate.SharedKeys.v17865, maskMove33), (EN.Certificate.SharedKeys.v21588, maskMove34), (EN.Certificate.SharedKeys.v21705, maskMove35), (EN.Certificate.SharedKeys.v22142, maskMove36), (EN.Certificate.SharedKeys.v22222, maskMove37), (EN.Certificate.SharedKeys.v22804, maskMove38), (EN.Certificate.SharedKeys.v22222, maskMove39), (EN.Certificate.SharedKeys.v22804, maskMove40), (EN.Certificate.SharedKeys.v22954, maskMove41), (EN.Certificate.SharedKeys.v23325, maskMove42), (EN.Certificate.SharedKeys.v21705, maskMove43), (EN.Certificate.SharedKeys.v22142, maskMove44), (EN.Certificate.SharedKeys.v22222, maskMove45), (EN.Certificate.SharedKeys.v22804, maskMove46), (EN.Certificate.SharedKeys.v22222, maskMove47), (EN.Certificate.SharedKeys.v22804, maskMove48), (EN.Certificate.SharedKeys.v22954, maskMove49), (EN.Certificate.SharedKeys.v23325, maskMove50), (EN.Certificate.SharedKeys.v23523, maskMove51), (EN.Certificate.SharedKeys.v23645, maskMove52), (EN.Certificate.SharedKeys.v23686, maskMove53), (EN.Certificate.SharedKeys.v23771, maskMove54), (EN.Certificate.SharedKeys.v23686, maskMove55), (EN.Certificate.SharedKeys.v23771, maskMove56), (EN.Certificate.SharedKeys.v23834, maskMove57), (EN.Certificate.SharedKeys.v23910, maskMove58)]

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
  replayPatternAt 4 ⟨633, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-963089) 67108864, #[(⟨6, 633, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6645, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39409, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39539, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39666, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39667, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39922, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39923, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40562, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40567, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40574, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04547, maskMove26), (EN.Certificate.SharedKeys.v16409, maskMove59), (EN.Certificate.SharedKeys.v16544, maskMove28), (EN.Certificate.SharedKeys.v17743, maskMove60), (EN.Certificate.SharedKeys.v17810, maskMove30), (EN.Certificate.SharedKeys.v17743, maskMove61), (EN.Certificate.SharedKeys.v17810, maskMove32), (EN.Certificate.SharedKeys.v21567, maskMove62), (EN.Certificate.SharedKeys.v21588, maskMove34), (EN.Certificate.SharedKeys.v22105, maskMove63), (EN.Certificate.SharedKeys.v22142, maskMove36), (EN.Certificate.SharedKeys.v22749, maskMove64), (EN.Certificate.SharedKeys.v22804, maskMove38), (EN.Certificate.SharedKeys.v22749, maskMove65), (EN.Certificate.SharedKeys.v22804, maskMove40), (EN.Certificate.SharedKeys.v23277, maskMove66), (EN.Certificate.SharedKeys.v23325, maskMove42), (EN.Certificate.SharedKeys.v22105, maskMove67), (EN.Certificate.SharedKeys.v22142, maskMove44), (EN.Certificate.SharedKeys.v22749, maskMove68), (EN.Certificate.SharedKeys.v22804, maskMove46), (EN.Certificate.SharedKeys.v22749, maskMove69), (EN.Certificate.SharedKeys.v22804, maskMove48), (EN.Certificate.SharedKeys.v23277, maskMove70), (EN.Certificate.SharedKeys.v23325, maskMove50), (EN.Certificate.SharedKeys.v23624, maskMove71), (EN.Certificate.SharedKeys.v23645, maskMove52), (EN.Certificate.SharedKeys.v23723, maskMove72), (EN.Certificate.SharedKeys.v23771, maskMove54), (EN.Certificate.SharedKeys.v23723, maskMove73), (EN.Certificate.SharedKeys.v23771, maskMove56), (EN.Certificate.SharedKeys.v23868, maskMove74), (EN.Certificate.SharedKeys.v23910, maskMove58)]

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
  replayPatternAt 4 ⟨633, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-1716147) 67108864, #[(⟨6, 633, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2546, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39409, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39541, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39666, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39667, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39672, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39673, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39922, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39923, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40564, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04546, maskMove75), (EN.Certificate.SharedKeys.v16430, maskMove76), (EN.Certificate.SharedKeys.v16572, maskMove29), (EN.Certificate.SharedKeys.v17743, maskMove60), (EN.Certificate.SharedKeys.v17810, maskMove30), (EN.Certificate.SharedKeys.v17782, maskMove77), (EN.Certificate.SharedKeys.v17865, maskMove33), (EN.Certificate.SharedKeys.v21567, maskMove62), (EN.Certificate.SharedKeys.v21588, maskMove34), (EN.Certificate.SharedKeys.v22177, maskMove78), (EN.Certificate.SharedKeys.v22222, maskMove37), (EN.Certificate.SharedKeys.v22749, maskMove64), (EN.Certificate.SharedKeys.v22804, maskMove38), (EN.Certificate.SharedKeys.v22915, maskMove79), (EN.Certificate.SharedKeys.v22954, maskMove41), (EN.Certificate.SharedKeys.v23277, maskMove66), (EN.Certificate.SharedKeys.v23325, maskMove42), (EN.Certificate.SharedKeys.v22177, maskMove80), (EN.Certificate.SharedKeys.v22222, maskMove45), (EN.Certificate.SharedKeys.v22749, maskMove68), (EN.Certificate.SharedKeys.v22804, maskMove46), (EN.Certificate.SharedKeys.v22915, maskMove81), (EN.Certificate.SharedKeys.v22954, maskMove49), (EN.Certificate.SharedKeys.v23277, maskMove70), (EN.Certificate.SharedKeys.v23325, maskMove50), (EN.Certificate.SharedKeys.v23663, maskMove82), (EN.Certificate.SharedKeys.v23686, maskMove53), (EN.Certificate.SharedKeys.v23723, maskMove72), (EN.Certificate.SharedKeys.v23771, maskMove54), (EN.Certificate.SharedKeys.v23800, maskMove83), (EN.Certificate.SharedKeys.v23834, maskMove57), (EN.Certificate.SharedKeys.v23868, maskMove74), (EN.Certificate.SharedKeys.v23910, maskMove58)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowMaskMovesOK pattern4 sizeOK4 2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-1716147) 67108864, #[(⟨6, 633, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2546, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39409, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39541, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39666, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39667, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39672, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39673, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39922, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39923, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40564, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨633, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-7142747) 67108864, #[(⟨6, 633, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39459, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39541, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39666, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39667, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39672, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40562, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40565, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40566, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40567, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40572, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04545, maskMove84), (EN.Certificate.SharedKeys.v21640, maskMove85), (EN.Certificate.SharedKeys.v21705, maskMove35), (EN.Certificate.SharedKeys.v22105, maskMove63), (EN.Certificate.SharedKeys.v22142, maskMove36), (EN.Certificate.SharedKeys.v22177, maskMove78), (EN.Certificate.SharedKeys.v22222, maskMove37), (EN.Certificate.SharedKeys.v22749, maskMove64), (EN.Certificate.SharedKeys.v22804, maskMove38), (EN.Certificate.SharedKeys.v22177, maskMove86), (EN.Certificate.SharedKeys.v22222, maskMove39), (EN.Certificate.SharedKeys.v22749, maskMove65), (EN.Certificate.SharedKeys.v22804, maskMove40), (EN.Certificate.SharedKeys.v22915, maskMove79), (EN.Certificate.SharedKeys.v22954, maskMove41), (EN.Certificate.SharedKeys.v23277, maskMove66), (EN.Certificate.SharedKeys.v23325, maskMove42), (EN.Certificate.SharedKeys.v23498, maskMove87), (EN.Certificate.SharedKeys.v23523, maskMove51), (EN.Certificate.SharedKeys.v23624, maskMove71), (EN.Certificate.SharedKeys.v23645, maskMove52), (EN.Certificate.SharedKeys.v23663, maskMove82), (EN.Certificate.SharedKeys.v23686, maskMove53), (EN.Certificate.SharedKeys.v23723, maskMove72), (EN.Certificate.SharedKeys.v23771, maskMove54), (EN.Certificate.SharedKeys.v23663, maskMove88), (EN.Certificate.SharedKeys.v23686, maskMove55), (EN.Certificate.SharedKeys.v23723, maskMove73), (EN.Certificate.SharedKeys.v23771, maskMove56), (EN.Certificate.SharedKeys.v23800, maskMove83), (EN.Certificate.SharedKeys.v23834, maskMove57), (EN.Certificate.SharedKeys.v23868, maskMove74), (EN.Certificate.SharedKeys.v23910, maskMove58)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowMaskMovesOK pattern6 sizeOK6 4 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-7142747) 67108864, #[(⟨6, 633, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 5, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39459, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39541, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39666, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39667, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39672, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40562, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40565, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40566, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40567, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40572, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 2), #[0, 0, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-2726735) 33554432, #[(⟨3, 7, 0, 1, #[0, 0, 1]⟩, 1), (⟨3, 7, 0, 1, #[0, 0, 2]⟩, -1), (⟨4, 15, 0, 3, #[1, 0, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[0, 1, 0, 0]⟩, -1), (⟨4, 31, 1, 3, #[0, 1, 0, 0]⟩, -1), (⟨4, 63, 0, 1, #[0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00093, maskMove89), (EN.Certificate.SharedKeys.v00383, maskMove90), (EN.Certificate.SharedKeys.v00550, maskMove91), (EN.Certificate.SharedKeys.v00644, maskMove92), (EN.Certificate.SharedKeys.v00697, maskMove93)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowMaskMovesOK pattern8 sizeOK8 2 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 2), #[0, 0, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-11259031) 67108864, #[(⟨3, 7, 0, 1, #[0, 0, 1]⟩, 1), (⟨3, 7, 0, 1, #[1, 0, 1]⟩, -1), (⟨4, 15, 0, 1, #[0, 0, 1, 0]⟩, -1), (⟨4, 31, 0, 1, #[0, 1, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[0, 0, 1, 0]⟩, -1), (⟨4, 63, 0, 1, #[0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00101, maskMove89), (EN.Certificate.SharedKeys.v00308, maskMove94), (EN.Certificate.SharedKeys.v00544, maskMove95), (EN.Certificate.SharedKeys.v00550, maskMove91), (EN.Certificate.SharedKeys.v00697, maskMove93)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowMaskMovesOK pattern9 sizeOK9 0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 1 ⟨7, (0, 1), (0, 2), #[0, 0, 1]⟩
    (ReplayMin.Minimum3.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-4269325) 67108864, #[(⟨3, 7, 0, 1, #[0, 0, 1]⟩, 1), (⟨3, 7, 0, 1, #[0, 1, 1]⟩, -1), (⟨4, 15, 0, 3, #[0, 0, 1, 0]⟩, -1), (⟨4, 31, 1, 3, #[0, 1, 0, 0]⟩, -1), (⟨4, 31, 0, 1, #[0, 0, 1, 0]⟩, -1), (⟨4, 63, 0, 1, #[0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00096, maskMove89), (EN.Certificate.SharedKeys.v00367, maskMove96), (EN.Certificate.SharedKeys.v00544, maskMove95), (EN.Certificate.SharedKeys.v00644, maskMove92), (EN.Certificate.SharedKeys.v00697, maskMove93)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowMaskMovesOK pattern10 sizeOK10 1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-629851) 33554432, #[(⟨4, 15, 0, 3, #[0, 0, 0, 2]⟩, 1), (⟨4, 15, 0, 3, #[0, 0, 0, 3]⟩, -1), (⟨5, 185, 4, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 6, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 221, 0, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 223, 0, 6, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 221, 3, 6, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00366, maskMove94), (EN.Certificate.SharedKeys.v02011, maskMove97), (EN.Certificate.SharedKeys.v02466, maskMove98), (EN.Certificate.SharedKeys.v02595, maskMove99), (EN.Certificate.SharedKeys.v02887, maskMove100), (EN.Certificate.SharedKeys.v02743, maskMove101), (EN.Certificate.SharedKeys.v03002, maskMove102), (EN.Certificate.SharedKeys.v03199, maskMove103), (EN.Certificate.SharedKeys.v03445, maskMove104)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowMaskMovesOK pattern11 sizeOK11 3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-1848869) 67108864, #[(⟨4, 15, 0, 3, #[0, 0, 0, 2]⟩, 1), (⟨4, 15, 0, 3, #[1, 0, 0, 2]⟩, -1), (⟨5, 31, 0, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 207, 0, 6, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 63, 0, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 0, 6, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 63, 1, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 191, 0, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00385, maskMove94), (EN.Certificate.SharedKeys.v00927, maskMove105), (EN.Certificate.SharedKeys.v01501, maskMove106), (EN.Certificate.SharedKeys.v01580, maskMove107), (EN.Certificate.SharedKeys.v02326, maskMove108), (EN.Certificate.SharedKeys.v02466, maskMove98), (EN.Certificate.SharedKeys.v02887, maskMove100), (EN.Certificate.SharedKeys.v03002, maskMove102), (EN.Certificate.SharedKeys.v03445, maskMove104)]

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
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (277245) 33554432, #[(⟨4, 15, 0, 3, #[0, 0, 0, 2]⟩, 1), (⟨4, 15, 0, 3, #[0, 1, 0, 2]⟩, -1), (⟨5, 59, 0, 1, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 221, 0, 3, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 63, 0, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 0, 6, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 187, 0, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 191, 0, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00375, maskMove94), (EN.Certificate.SharedKeys.v01125, maskMove109), (EN.Certificate.SharedKeys.v01501, maskMove106), (EN.Certificate.SharedKeys.v02088, maskMove110), (EN.Certificate.SharedKeys.v02326, maskMove108), (EN.Certificate.SharedKeys.v02595, maskMove99), (EN.Certificate.SharedKeys.v02887, maskMove100), (EN.Certificate.SharedKeys.v03199, maskMove103), (EN.Certificate.SharedKeys.v03445, maskMove104)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowMaskMovesOK pattern13 sizeOK13 1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (1, 2), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (627785) 67108864, #[(⟨4, 15, 0, 3, #[0, 0, 0, 2]⟩, 1), (⟨4, 15, 0, 3, #[0, 0, 1, 2]⟩, -1), (⟨5, 59, 1, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 221, 3, 6, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 63, 1, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 2, 7, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 187, 0, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 254, 1, 7, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 191, 0, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 1, 7, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00369, maskMove94), (EN.Certificate.SharedKeys.v01206, maskMove111), (EN.Certificate.SharedKeys.v01580, maskMove107), (EN.Certificate.SharedKeys.v02088, maskMove110), (EN.Certificate.SharedKeys.v02326, maskMove108), (EN.Certificate.SharedKeys.v02743, maskMove101), (EN.Certificate.SharedKeys.v03002, maskMove102), (EN.Certificate.SharedKeys.v03199, maskMove103), (EN.Certificate.SharedKeys.v03445, maskMove104)]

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
  replayPatternAt 3 ⟨185, (1, 2), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-2728937) 67108864, #[(⟨5, 185, 4, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 4, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 5, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 6, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 7, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 6, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5941, 0, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5941, 4, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 4, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 9, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02011, maskMove17), (EN.Certificate.SharedKeys.v04554, maskMove26), (EN.Certificate.SharedKeys.v06188, maskMove112), (EN.Certificate.SharedKeys.v06346, maskMove2), (EN.Certificate.SharedKeys.v08837, maskMove4), (EN.Certificate.SharedKeys.v06381, maskMove113), (EN.Certificate.SharedKeys.v08886, maskMove114), (EN.Certificate.SharedKeys.v09153, maskMove6), (EN.Certificate.SharedKeys.v12131, maskMove8), (EN.Certificate.SharedKeys.v12306, maskMove19), (EN.Certificate.SharedKeys.v12356, maskMove21), (EN.Certificate.SharedKeys.v12532, maskMove115), (EN.Certificate.SharedKeys.v12624, maskMove12), (EN.Certificate.SharedKeys.v12576, maskMove23), (EN.Certificate.SharedKeys.v12720, maskMove25), (EN.Certificate.SharedKeys.v13022, maskMove14), (EN.Certificate.SharedKeys.v13381, maskMove16)]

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

end EN.Certificate.ReplayDegreeRows.Rows03440
end
