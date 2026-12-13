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
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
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
public import ENReplay.Keys.P002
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
public import EN.Certificate.ReplayCatalogueKeys.Size5Part001
public import ENReplay.Keys.P003
public import ENReplay.Keys.P004

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows03328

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
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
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
  level := 3
  source := 185
  destination := 185
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 4
  source := 633
  destination := 633
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 4
  source := 889
  destination := 761
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 4
  source := 2681
  destination := 762
  witness := ⟨#[0, 2, 1, 3, 5, 4], #[0, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 4
  source := 2937
  destination := 1781
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 8825
  destination := 762
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 4
  source := 9081
  destination := 1781
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 4
  source := 10873
  destination := 1788
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 11129
  destination := 5875
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 17017
  destination := 5907
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 17273
  destination := 5911
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 19065
  destination := 5941
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 19321
  destination := 5943
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 25209
  destination := 5941
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 25465
  destination := 5943
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 27257
  destination := 5949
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
  source := 2921
  destination := 923
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 9065
  destination := 923
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 11113
  destination := 5873
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 17257
  destination := 926
  witness := ⟨#[4, 0, 2, 3, 1, 5], #[1, 4, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 19305
  destination := 1885
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 25449
  destination := 1885
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 27497
  destination := 5950
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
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
  source := 10857
  destination := 1780
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 19049
  destination := 1881
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 27241
  destination := 5948
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 17001
  destination := 760
  witness := ⟨#[4, 1, 2, 3, 0, 5], #[4, 1, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 25193
  destination := 1881
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 2297
  destination := 2297
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 3321
  destination := 2553
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 133369
  destination := 2554
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 134393
  destination := 6645
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 1050873
  destination := 39475
  witness := ⟨#[0, 2, 3, 4, 6, 1, 5], #[0, 5, 1, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1051897
  destination := 39539
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1181945
  destination := 39541
  witness := ⟨#[0, 3, 4, 2, 6, 5, 1], #[0, 6, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 1182969
  destination := 39667
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 3289
  destination := 2545
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 134361
  destination := 6641
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 1051865
  destination := 39538
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 1182937
  destination := 39666
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 1050841
  destination := 39459
  witness := ⟨#[0, 2, 3, 4, 6, 1, 5], #[0, 5, 1, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 1181913
  destination := 39540
  witness := ⟨#[0, 3, 4, 2, 6, 5, 1], #[0, 6, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 2
  source := 15
  destination := 15
  witness := ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩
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
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 3
  source := 599
  destination := 221
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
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

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨633, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-100003) 67108864, #[(⟨6, 633, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2546, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39409, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39541, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39666, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39667, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39672, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39673, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39922, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39923, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40564, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04494, maskMove0), (EN.Certificate.SharedKeys.v16415, maskMove1), (EN.Certificate.SharedKeys.v16550, maskMove2), (EN.Certificate.SharedKeys.v17732, maskMove3), (EN.Certificate.SharedKeys.v17786, maskMove4), (EN.Certificate.SharedKeys.v17767, maskMove5), (EN.Certificate.SharedKeys.v17851, maskMove6), (EN.Certificate.SharedKeys.v21558, maskMove7), (EN.Certificate.SharedKeys.v21572, maskMove8), (EN.Certificate.SharedKeys.v22145, maskMove9), (EN.Certificate.SharedKeys.v22190, maskMove10), (EN.Certificate.SharedKeys.v22709, maskMove11), (EN.Certificate.SharedKeys.v22764, maskMove12), (EN.Certificate.SharedKeys.v22885, maskMove13), (EN.Certificate.SharedKeys.v22924, maskMove14), (EN.Certificate.SharedKeys.v23241, maskMove15), (EN.Certificate.SharedKeys.v23289, maskMove16), (EN.Certificate.SharedKeys.v22145, maskMove17), (EN.Certificate.SharedKeys.v22190, maskMove18), (EN.Certificate.SharedKeys.v22709, maskMove19), (EN.Certificate.SharedKeys.v22764, maskMove20), (EN.Certificate.SharedKeys.v22885, maskMove21), (EN.Certificate.SharedKeys.v22924, maskMove22), (EN.Certificate.SharedKeys.v23241, maskMove23), (EN.Certificate.SharedKeys.v23289, maskMove24), (EN.Certificate.SharedKeys.v23648, maskMove25), (EN.Certificate.SharedKeys.v23671, maskMove26), (EN.Certificate.SharedKeys.v23712, maskMove27), (EN.Certificate.SharedKeys.v23760, maskMove28), (EN.Certificate.SharedKeys.v23791, maskMove29), (EN.Certificate.SharedKeys.v23825, maskMove30), (EN.Certificate.SharedKeys.v23859, maskMove31), (EN.Certificate.SharedKeys.v23901, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowMaskMovesOK pattern0 sizeOK0 2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-100003) 67108864, #[(⟨6, 633, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2546, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39409, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39541, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39666, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39667, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39672, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39673, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39922, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39923, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40564, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨633, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-290631) 33554432, #[(⟨6, 633, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39459, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39541, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39666, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39667, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39672, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40562, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40565, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40566, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40567, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40572, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04493, maskMove33), (EN.Certificate.SharedKeys.v21627, maskMove34), (EN.Certificate.SharedKeys.v21692, maskMove35), (EN.Certificate.SharedKeys.v22079, maskMove36), (EN.Certificate.SharedKeys.v22116, maskMove37), (EN.Certificate.SharedKeys.v22145, maskMove9), (EN.Certificate.SharedKeys.v22190, maskMove10), (EN.Certificate.SharedKeys.v22709, maskMove11), (EN.Certificate.SharedKeys.v22764, maskMove12), (EN.Certificate.SharedKeys.v22145, maskMove38), (EN.Certificate.SharedKeys.v22190, maskMove39), (EN.Certificate.SharedKeys.v22709, maskMove40), (EN.Certificate.SharedKeys.v22764, maskMove41), (EN.Certificate.SharedKeys.v22885, maskMove13), (EN.Certificate.SharedKeys.v22924, maskMove14), (EN.Certificate.SharedKeys.v23241, maskMove15), (EN.Certificate.SharedKeys.v23289, maskMove16), (EN.Certificate.SharedKeys.v23482, maskMove42), (EN.Certificate.SharedKeys.v23507, maskMove43), (EN.Certificate.SharedKeys.v23611, maskMove44), (EN.Certificate.SharedKeys.v23632, maskMove45), (EN.Certificate.SharedKeys.v23648, maskMove25), (EN.Certificate.SharedKeys.v23671, maskMove26), (EN.Certificate.SharedKeys.v23712, maskMove27), (EN.Certificate.SharedKeys.v23760, maskMove28), (EN.Certificate.SharedKeys.v23648, maskMove46), (EN.Certificate.SharedKeys.v23671, maskMove47), (EN.Certificate.SharedKeys.v23712, maskMove48), (EN.Certificate.SharedKeys.v23760, maskMove49), (EN.Certificate.SharedKeys.v23791, maskMove29), (EN.Certificate.SharedKeys.v23825, maskMove30), (EN.Certificate.SharedKeys.v23859, maskMove31), (EN.Certificate.SharedKeys.v23901, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowMaskMovesOK pattern2 sizeOK2 4 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-290631) 33554432, #[(⟨6, 633, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39459, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39541, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39666, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39667, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39672, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40562, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40565, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40566, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40567, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40572, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-2503729) 67108864, #[(⟨5, 185, 0, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1781, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1788, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5943, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 5949, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01863, maskMove50), (EN.Certificate.SharedKeys.v04502, maskMove51), (EN.Certificate.SharedKeys.v06086, maskMove52), (EN.Certificate.SharedKeys.v06227, maskMove53), (EN.Certificate.SharedKeys.v08676, maskMove54), (EN.Certificate.SharedKeys.v06227, maskMove55), (EN.Certificate.SharedKeys.v08676, maskMove56), (EN.Certificate.SharedKeys.v09104, maskMove57), (EN.Certificate.SharedKeys.v12035, maskMove58), (EN.Certificate.SharedKeys.v12297, maskMove59), (EN.Certificate.SharedKeys.v12399, maskMove60), (EN.Certificate.SharedKeys.v12555, maskMove61), (EN.Certificate.SharedKeys.v12706, maskMove62), (EN.Certificate.SharedKeys.v12555, maskMove63), (EN.Certificate.SharedKeys.v12706, maskMove64), (EN.Certificate.SharedKeys.v12970, maskMove65), (EN.Certificate.SharedKeys.v13329, maskMove66)]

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
  replayPatternAt 3 ⟨185, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-1464291) 33554432, #[(⟨5, 185, 0, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 663, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1781, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5873, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5911, 1, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5943, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 5950, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01862, maskMove50), (EN.Certificate.SharedKeys.v04774, maskMove67), (EN.Certificate.SharedKeys.v06086, maskMove52), (EN.Certificate.SharedKeys.v07152, maskMove68), (EN.Certificate.SharedKeys.v08676, maskMove54), (EN.Certificate.SharedKeys.v07152, maskMove69), (EN.Certificate.SharedKeys.v08676, maskMove56), (EN.Certificate.SharedKeys.v11952, maskMove70), (EN.Certificate.SharedKeys.v12035, maskMove58), (EN.Certificate.SharedKeys.v07259, maskMove71), (EN.Certificate.SharedKeys.v12399, maskMove60), (EN.Certificate.SharedKeys.v09941, maskMove72), (EN.Certificate.SharedKeys.v12706, maskMove62), (EN.Certificate.SharedKeys.v09941, maskMove73), (EN.Certificate.SharedKeys.v12706, maskMove64), (EN.Certificate.SharedKeys.v13116, maskMove74), (EN.Certificate.SharedKeys.v13329, maskMove66)]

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
  replayPatternAt 3 ⟨185, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-148057) 4194304, #[(⟨5, 185, 0, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5948, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01861, maskMove75), (EN.Certificate.SharedKeys.v05183, maskMove76), (EN.Certificate.SharedKeys.v06227, maskMove53), (EN.Certificate.SharedKeys.v07152, maskMove68), (EN.Certificate.SharedKeys.v08676, maskMove54), (EN.Certificate.SharedKeys.v08549, maskMove77), (EN.Certificate.SharedKeys.v09104, maskMove57), (EN.Certificate.SharedKeys.v11952, maskMove70), (EN.Certificate.SharedKeys.v12035, maskMove58), (EN.Certificate.SharedKeys.v09569, maskMove78), (EN.Certificate.SharedKeys.v12555, maskMove61), (EN.Certificate.SharedKeys.v09941, maskMove72), (EN.Certificate.SharedKeys.v12706, maskMove62), (EN.Certificate.SharedKeys.v12807, maskMove79), (EN.Certificate.SharedKeys.v12970, maskMove65), (EN.Certificate.SharedKeys.v13116, maskMove74), (EN.Certificate.SharedKeys.v13329, maskMove66)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowMaskMovesOK pattern6 sizeOK6 2 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-148057) 4194304, #[(⟨5, 185, 0, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5948, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-5635649) 67108864, #[(⟨5, 185, 0, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 760, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5907, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5911, 1, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5941, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1885, 3, 10, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5943, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 5948, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01860, maskMove50), (EN.Certificate.SharedKeys.v05989, maskMove80), (EN.Certificate.SharedKeys.v12297, maskMove59), (EN.Certificate.SharedKeys.v07259, maskMove71), (EN.Certificate.SharedKeys.v12399, maskMove60), (EN.Certificate.SharedKeys.v09569, maskMove78), (EN.Certificate.SharedKeys.v12555, maskMove61), (EN.Certificate.SharedKeys.v09941, maskMove72), (EN.Certificate.SharedKeys.v12706, maskMove62), (EN.Certificate.SharedKeys.v09569, maskMove81), (EN.Certificate.SharedKeys.v12555, maskMove63), (EN.Certificate.SharedKeys.v09941, maskMove73), (EN.Certificate.SharedKeys.v12706, maskMove64), (EN.Certificate.SharedKeys.v12807, maskMove79), (EN.Certificate.SharedKeys.v12970, maskMove65), (EN.Certificate.SharedKeys.v13116, maskMove74), (EN.Certificate.SharedKeys.v13329, maskMove66)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowMaskMovesOK pattern8 sizeOK8 4 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨633, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-934863) 67108864, #[(⟨6, 633, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2297, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6645, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6652, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39667, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39673, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39667, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39673, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40567, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40573, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04502, maskMove51), (EN.Certificate.SharedKeys.v16141, maskMove82), (EN.Certificate.SharedKeys.v16529, maskMove83), (EN.Certificate.SharedKeys.v16552, maskMove2), (EN.Certificate.SharedKeys.v17788, maskMove4), (EN.Certificate.SharedKeys.v16552, maskMove84), (EN.Certificate.SharedKeys.v17788, maskMove85), (EN.Certificate.SharedKeys.v17853, maskMove6), (EN.Certificate.SharedKeys.v21574, maskMove8), (EN.Certificate.SharedKeys.v21686, maskMove35), (EN.Certificate.SharedKeys.v22117, maskMove37), (EN.Certificate.SharedKeys.v22191, maskMove10), (EN.Certificate.SharedKeys.v22765, maskMove12), (EN.Certificate.SharedKeys.v22191, maskMove39), (EN.Certificate.SharedKeys.v22765, maskMove41), (EN.Certificate.SharedKeys.v22925, maskMove14), (EN.Certificate.SharedKeys.v23290, maskMove16), (EN.Certificate.SharedKeys.v21693, maskMove86), (EN.Certificate.SharedKeys.v22118, maskMove87), (EN.Certificate.SharedKeys.v22192, maskMove18), (EN.Certificate.SharedKeys.v22766, maskMove20), (EN.Certificate.SharedKeys.v22192, maskMove88), (EN.Certificate.SharedKeys.v22766, maskMove89), (EN.Certificate.SharedKeys.v22926, maskMove22), (EN.Certificate.SharedKeys.v23291, maskMove24), (EN.Certificate.SharedKeys.v23508, maskMove43), (EN.Certificate.SharedKeys.v23633, maskMove45), (EN.Certificate.SharedKeys.v23672, maskMove26), (EN.Certificate.SharedKeys.v23761, maskMove28), (EN.Certificate.SharedKeys.v23672, maskMove47), (EN.Certificate.SharedKeys.v23761, maskMove49), (EN.Certificate.SharedKeys.v23826, maskMove30), (EN.Certificate.SharedKeys.v23902, maskMove32)]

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
  replayPatternAt 4 ⟨633, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-736065) 33554432, #[(⟨6, 633, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6645, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39409, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39667, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39922, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39667, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39922, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40562, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40567, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40574, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04501, maskMove51), (EN.Certificate.SharedKeys.v16399, maskMove90), (EN.Certificate.SharedKeys.v16529, maskMove83), (EN.Certificate.SharedKeys.v17733, maskMove3), (EN.Certificate.SharedKeys.v17788, maskMove4), (EN.Certificate.SharedKeys.v17733, maskMove91), (EN.Certificate.SharedKeys.v17788, maskMove85), (EN.Certificate.SharedKeys.v21559, maskMove7), (EN.Certificate.SharedKeys.v21574, maskMove8), (EN.Certificate.SharedKeys.v22080, maskMove36), (EN.Certificate.SharedKeys.v22117, maskMove37), (EN.Certificate.SharedKeys.v22710, maskMove11), (EN.Certificate.SharedKeys.v22765, maskMove12), (EN.Certificate.SharedKeys.v22710, maskMove40), (EN.Certificate.SharedKeys.v22765, maskMove41), (EN.Certificate.SharedKeys.v23242, maskMove15), (EN.Certificate.SharedKeys.v23290, maskMove16), (EN.Certificate.SharedKeys.v22081, maskMove92), (EN.Certificate.SharedKeys.v22118, maskMove87), (EN.Certificate.SharedKeys.v22711, maskMove19), (EN.Certificate.SharedKeys.v22766, maskMove20), (EN.Certificate.SharedKeys.v22711, maskMove93), (EN.Certificate.SharedKeys.v22766, maskMove89), (EN.Certificate.SharedKeys.v23243, maskMove23), (EN.Certificate.SharedKeys.v23291, maskMove24), (EN.Certificate.SharedKeys.v23612, maskMove44), (EN.Certificate.SharedKeys.v23633, maskMove45), (EN.Certificate.SharedKeys.v23713, maskMove27), (EN.Certificate.SharedKeys.v23761, maskMove28), (EN.Certificate.SharedKeys.v23713, maskMove48), (EN.Certificate.SharedKeys.v23761, maskMove49), (EN.Certificate.SharedKeys.v23860, maskMove31), (EN.Certificate.SharedKeys.v23902, maskMove32)]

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
  replayPatternAt 4 ⟨633, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-440785) 33554432, #[(⟨6, 633, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2546, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39409, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04500, maskMove0), (EN.Certificate.SharedKeys.v16416, maskMove1), (EN.Certificate.SharedKeys.v16552, maskMove2), (EN.Certificate.SharedKeys.v17733, maskMove3), (EN.Certificate.SharedKeys.v17788, maskMove4), (EN.Certificate.SharedKeys.v17768, maskMove5), (EN.Certificate.SharedKeys.v17853, maskMove6), (EN.Certificate.SharedKeys.v21559, maskMove7), (EN.Certificate.SharedKeys.v21574, maskMove8), (EN.Certificate.SharedKeys.v22146, maskMove9), (EN.Certificate.SharedKeys.v22191, maskMove10), (EN.Certificate.SharedKeys.v22710, maskMove11), (EN.Certificate.SharedKeys.v22765, maskMove12), (EN.Certificate.SharedKeys.v22886, maskMove13), (EN.Certificate.SharedKeys.v22925, maskMove14), (EN.Certificate.SharedKeys.v23242, maskMove15), (EN.Certificate.SharedKeys.v23290, maskMove16), (EN.Certificate.SharedKeys.v22147, maskMove17), (EN.Certificate.SharedKeys.v22192, maskMove18), (EN.Certificate.SharedKeys.v22711, maskMove19), (EN.Certificate.SharedKeys.v22766, maskMove20), (EN.Certificate.SharedKeys.v22887, maskMove21), (EN.Certificate.SharedKeys.v22926, maskMove22), (EN.Certificate.SharedKeys.v23243, maskMove23), (EN.Certificate.SharedKeys.v23291, maskMove24), (EN.Certificate.SharedKeys.v23649, maskMove25), (EN.Certificate.SharedKeys.v23672, maskMove26), (EN.Certificate.SharedKeys.v23713, maskMove27), (EN.Certificate.SharedKeys.v23761, maskMove28), (EN.Certificate.SharedKeys.v23792, maskMove29), (EN.Certificate.SharedKeys.v23826, maskMove30), (EN.Certificate.SharedKeys.v23860, maskMove31), (EN.Certificate.SharedKeys.v23902, maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowMaskMovesOK pattern11 sizeOK11 2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-440785) 33554432, #[(⟨6, 633, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2546, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39409, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨633, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (1103991) 67108864, #[(⟨6, 633, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39459, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39541, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39666, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39667, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39672, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40562, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40565, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40566, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40567, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40572, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04499, maskMove51), (EN.Certificate.SharedKeys.v21622, maskMove34), (EN.Certificate.SharedKeys.v21686, maskMove35), (EN.Certificate.SharedKeys.v22080, maskMove36), (EN.Certificate.SharedKeys.v22117, maskMove37), (EN.Certificate.SharedKeys.v22146, maskMove9), (EN.Certificate.SharedKeys.v22191, maskMove10), (EN.Certificate.SharedKeys.v22710, maskMove11), (EN.Certificate.SharedKeys.v22765, maskMove12), (EN.Certificate.SharedKeys.v22146, maskMove38), (EN.Certificate.SharedKeys.v22191, maskMove39), (EN.Certificate.SharedKeys.v22710, maskMove40), (EN.Certificate.SharedKeys.v22765, maskMove41), (EN.Certificate.SharedKeys.v22886, maskMove13), (EN.Certificate.SharedKeys.v22925, maskMove14), (EN.Certificate.SharedKeys.v23242, maskMove15), (EN.Certificate.SharedKeys.v23290, maskMove16), (EN.Certificate.SharedKeys.v23483, maskMove42), (EN.Certificate.SharedKeys.v23508, maskMove43), (EN.Certificate.SharedKeys.v23612, maskMove44), (EN.Certificate.SharedKeys.v23633, maskMove45), (EN.Certificate.SharedKeys.v23649, maskMove25), (EN.Certificate.SharedKeys.v23672, maskMove26), (EN.Certificate.SharedKeys.v23713, maskMove27), (EN.Certificate.SharedKeys.v23761, maskMove28), (EN.Certificate.SharedKeys.v23649, maskMove46), (EN.Certificate.SharedKeys.v23672, maskMove47), (EN.Certificate.SharedKeys.v23713, maskMove48), (EN.Certificate.SharedKeys.v23761, maskMove49), (EN.Certificate.SharedKeys.v23792, maskMove29), (EN.Certificate.SharedKeys.v23826, maskMove30), (EN.Certificate.SharedKeys.v23860, maskMove31), (EN.Certificate.SharedKeys.v23902, maskMove32)]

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
  replayPatternAt 4 ⟨633, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-145113) 33554432, #[(⟨6, 633, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39459, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39541, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39666, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39667, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39672, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40562, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40565, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40566, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40567, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40572, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04498, maskMove51), (EN.Certificate.SharedKeys.v21628, maskMove94), (EN.Certificate.SharedKeys.v21693, maskMove86), (EN.Certificate.SharedKeys.v22081, maskMove92), (EN.Certificate.SharedKeys.v22118, maskMove87), (EN.Certificate.SharedKeys.v22147, maskMove17), (EN.Certificate.SharedKeys.v22192, maskMove18), (EN.Certificate.SharedKeys.v22711, maskMove19), (EN.Certificate.SharedKeys.v22766, maskMove20), (EN.Certificate.SharedKeys.v22147, maskMove95), (EN.Certificate.SharedKeys.v22192, maskMove88), (EN.Certificate.SharedKeys.v22711, maskMove93), (EN.Certificate.SharedKeys.v22766, maskMove89), (EN.Certificate.SharedKeys.v22887, maskMove21), (EN.Certificate.SharedKeys.v22926, maskMove22), (EN.Certificate.SharedKeys.v23243, maskMove23), (EN.Certificate.SharedKeys.v23291, maskMove24), (EN.Certificate.SharedKeys.v23483, maskMove42), (EN.Certificate.SharedKeys.v23508, maskMove43), (EN.Certificate.SharedKeys.v23612, maskMove44), (EN.Certificate.SharedKeys.v23633, maskMove45), (EN.Certificate.SharedKeys.v23649, maskMove25), (EN.Certificate.SharedKeys.v23672, maskMove26), (EN.Certificate.SharedKeys.v23713, maskMove27), (EN.Certificate.SharedKeys.v23761, maskMove28), (EN.Certificate.SharedKeys.v23649, maskMove46), (EN.Certificate.SharedKeys.v23672, maskMove47), (EN.Certificate.SharedKeys.v23713, maskMove48), (EN.Certificate.SharedKeys.v23761, maskMove49), (EN.Certificate.SharedKeys.v23792, maskMove29), (EN.Certificate.SharedKeys.v23826, maskMove30), (EN.Certificate.SharedKeys.v23860, maskMove31), (EN.Certificate.SharedKeys.v23902, maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowMaskMovesOK pattern14 sizeOK14 5 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 3), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-1774703) 67108864, #[(⟨4, 15, 0, 2, #[0, 0, 0, 2]⟩, 1), (⟨4, 15, 0, 2, #[0, 0, 0, 3]⟩, -1), (⟨5, 185, 0, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 221, 0, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 0, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 221, 2, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 223, 2, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00331, maskMove96), (EN.Certificate.SharedKeys.v01884, maskMove97), (EN.Certificate.SharedKeys.v02443, maskMove98), (EN.Certificate.SharedKeys.v02570, maskMove99), (EN.Certificate.SharedKeys.v02824, maskMove100), (EN.Certificate.SharedKeys.v02646, maskMove101), (EN.Certificate.SharedKeys.v02947, maskMove102), (EN.Certificate.SharedKeys.v03128, maskMove103), (EN.Certificate.SharedKeys.v03374, maskMove104)]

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

end EN.Certificate.ReplayDegreeRows.Rows03328
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03344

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
  source := 31
  destination := 31
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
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
  source := 287
  destination := 63
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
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
  source := 543
  destination := 207
  witness := ⟨#[0, 1, 4, 2, 3], #[0, 1, 3, 4, 2]⟩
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
  source := 799
  destination := 223
  witness := ⟨#[0, 3, 2, 4, 1], #[0, 4, 2, 1, 3]⟩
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
  source := 87
  destination := 59
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 3
  source := 343
  destination := 187
  witness := ⟨#[0, 1, 2, 4, 3], #[0, 1, 2, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 3
  source := 599
  destination := 221
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 3
  source := 855
  destination := 254
  witness := ⟨#[0, 2, 3, 4, 1], #[0, 4, 1, 2, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 3
  source := 279
  destination := 59
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 3
  source := 791
  destination := 221
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 3
  source := 185
  destination := 185
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 633
  destination := 633
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 4
  source := 889
  destination := 761
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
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
  source := 2937
  destination := 1781
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 8825
  destination := 762
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 9081
  destination := 1781
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 10873
  destination := 1788
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 11129
  destination := 5875
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 17017
  destination := 5907
  witness := ⟨#[2, 0, 1, 5, 3, 4], #[1, 2, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 17273
  destination := 5911
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 19065
  destination := 5941
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 19321
  destination := 5943
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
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
  source := 25465
  destination := 5943
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 27257
  destination := 5949
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 4
  source := 27513
  destination := 5951
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 4
  source := 873
  destination := 663
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 4
  source := 2921
  destination := 923
  witness := ⟨#[2, 0, 1, 4, 3, 5], #[1, 2, 0, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 4
  source := 9065
  destination := 923
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 4
  source := 11113
  destination := 5873
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 4
  source := 17257
  destination := 926
  witness := ⟨#[4, 0, 2, 3, 1, 5], #[1, 4, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 4
  source := 19305
  destination := 1885
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 4
  source := 25449
  destination := 1885
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 4
  source := 27497
  destination := 5950
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 4
  source := 2665
  destination := 694
  witness := ⟨#[1, 2, 0, 3, 4, 5], #[2, 0, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 4
  source := 10857
  destination := 1780
  witness := ⟨#[0, 3, 1, 2, 5, 4], #[0, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 4
  source := 19049
  destination := 1881
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 4
  source := 27241
  destination := 5948
  witness := ⟨#[5, 0, 3, 4, 1, 2], #[1, 4, 5, 2, 3, 0]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 4
  source := 8809
  destination := 694
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 4
  source := 25193
  destination := 1881
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 4
  source := 17001
  destination := 760
  witness := ⟨#[4, 1, 2, 3, 0, 5], #[4, 1, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 2297
  destination := 2297
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 3321
  destination := 2553
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 18681
  destination := 2554
  witness := ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 19705
  destination := 6645
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 133369
  destination := 2554
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 134393
  destination := 6645
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 149753
  destination := 6652
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 150777
  destination := 39411
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 526585
  destination := 39475
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 527609
  destination := 39539
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 542969
  destination := 39541
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 543993
  destination := 39667
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 657657
  destination := 39541
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 658681
  destination := 39667
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 674041
  destination := 39673
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 675065
  destination := 39923
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1050873
  destination := 39475
  witness := ⟨#[0, 2, 3, 4, 6, 1, 5], #[0, 5, 1, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 1051897
  destination := 39539
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 1067257
  destination := 39541
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 1068281
  destination := 39667
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 1181945
  destination := 39541
  witness := ⟨#[0, 3, 4, 2, 6, 5, 1], #[0, 6, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 1182969
  destination := 39667
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 1198329
  destination := 39673
  witness := ⟨#[0, 4, 2, 3, 6, 5, 1], #[0, 6, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1199353
  destination := 39923
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1575161
  destination := 40499
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1576185
  destination := 40563
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1591545
  destination := 40565
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1592569
  destination := 40567
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1706233
  destination := 40565
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1707257
  destination := 40567
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1722617
  destination := 40573
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1723641
  destination := 40575
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 3289
  destination := 2545
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 19673
  destination := 6641
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 134361
  destination := 6641
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 150745
  destination := 39409
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 527577
  destination := 39538
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 543961
  destination := 39666
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 658649
  destination := 39666
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 675033
  destination := 39922
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1051865
  destination := 39538
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1068249
  destination := 39666
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 1182937
  destination := 39666
  witness := ⟨#[0, 2, 4, 3, 6, 5, 1], #[0, 6, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 1199321
  destination := 39922
  witness := ⟨#[0, 2, 3, 4, 6, 5, 1], #[0, 6, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 1576153
  destination := 40562
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 1592537
  destination := 40566
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 1707225
  destination := 40566
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 1723609
  destination := 40574
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 18649
  destination := 2546
  witness := ⟨#[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 149721
  destination := 6644
  witness := ⟨#[0, 3, 1, 2, 5, 6, 4], #[0, 2, 3, 1, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 542937
  destination := 39540
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 674009
  destination := 39672
  witness := ⟨#[0, 4, 2, 3, 5, 6, 1], #[0, 6, 2, 3, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 1067225
  destination := 39540
  witness := ⟨#[0, 3, 2, 4, 6, 5, 1], #[0, 6, 2, 1, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 1198297
  destination := 39672
  witness := ⟨#[0, 4, 2, 3, 6, 5, 1], #[0, 6, 2, 3, 1, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 5
  source := 1591513
  destination := 40564
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 5
  source := 1722585
  destination := 40572
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 5
  source := 133337
  destination := 2546
  witness := ⟨#[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 5
  source := 657625
  destination := 39540
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 5
  source := 1181913
  destination := 39540
  witness := ⟨#[0, 3, 4, 2, 6, 5, 1], #[0, 6, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 5
  source := 1706201
  destination := 40564
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 4
  source := 633
  destination := 633
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 5
  source := 526553
  destination := 39459
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove109 : CheckedMaskMove where
  level := 5
  source := 1575129
  destination := 40498
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove110 : CheckedMaskMove where
  level := 3
  source := 535
  destination := 185
  witness := ⟨#[1, 2, 3, 0, 4], #[3, 0, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove111 : CheckedMaskMove where
  level := 3
  source := 543
  destination := 207
  witness := ⟨#[0, 2, 3, 1, 4], #[0, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove112 : CheckedMaskMove where
  level := 3
  source := 799
  destination := 223
  witness := ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 1), (0, 3), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (168401) 33554432, #[(⟨4, 15, 0, 2, #[0, 0, 0, 2]⟩, 1), (⟨4, 15, 0, 2, #[1, 0, 0, 2]⟩, -1), (⟨5, 31, 0, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 207, 0, 1, #[0, 0, 2, 0, 0]⟩, -1), (⟨5, 63, 0, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 0, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 2, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 191, 0, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00350, maskMove0), (EN.Certificate.SharedKeys.v00909, maskMove1), (EN.Certificate.SharedKeys.v01485, maskMove2), (EN.Certificate.SharedKeys.v01559, maskMove3), (EN.Certificate.SharedKeys.v02310, maskMove4), (EN.Certificate.SharedKeys.v02443, maskMove5), (EN.Certificate.SharedKeys.v02824, maskMove6), (EN.Certificate.SharedKeys.v02947, maskMove7), (EN.Certificate.SharedKeys.v03374, maskMove8)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 3), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (681423) 67108864, #[(⟨4, 15, 0, 2, #[0, 0, 0, 2]⟩, 1), (⟨4, 15, 0, 2, #[0, 1, 0, 2]⟩, -1), (⟨5, 59, 0, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 221, 0, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 63, 0, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 0, 2, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 187, 0, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 191, 0, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00340, maskMove0), (EN.Certificate.SharedKeys.v01143, maskMove9), (EN.Certificate.SharedKeys.v01485, maskMove2), (EN.Certificate.SharedKeys.v02067, maskMove10), (EN.Certificate.SharedKeys.v02310, maskMove4), (EN.Certificate.SharedKeys.v02570, maskMove11), (EN.Certificate.SharedKeys.v02824, maskMove6), (EN.Certificate.SharedKeys.v03128, maskMove12), (EN.Certificate.SharedKeys.v03374, maskMove8)]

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
  replayPatternAt 2 ⟨15, (0, 1), (0, 3), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-134685) 33554432, #[(⟨4, 15, 0, 2, #[0, 0, 0, 2]⟩, 1), (⟨4, 15, 0, 2, #[0, 0, 1, 2]⟩, -1), (⟨5, 59, 1, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 221, 2, 3, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 63, 1, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 2, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 187, 0, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 254, 1, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 191, 0, 3, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 1, 3, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00334, maskMove0), (EN.Certificate.SharedKeys.v01185, maskMove13), (EN.Certificate.SharedKeys.v01559, maskMove3), (EN.Certificate.SharedKeys.v02067, maskMove10), (EN.Certificate.SharedKeys.v02310, maskMove4), (EN.Certificate.SharedKeys.v02646, maskMove14), (EN.Certificate.SharedKeys.v02947, maskMove7), (EN.Certificate.SharedKeys.v03128, maskMove12), (EN.Certificate.SharedKeys.v03374, maskMove8)]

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
  replayPatternAt 3 ⟨185, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (33077) 2097152, #[(⟨5, 185, 0, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5941, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01884, maskMove15), (EN.Certificate.SharedKeys.v04508, maskMove16), (EN.Certificate.SharedKeys.v06093, maskMove17), (EN.Certificate.SharedKeys.v06234, maskMove18), (EN.Certificate.SharedKeys.v08683, maskMove19), (EN.Certificate.SharedKeys.v06255, maskMove20), (EN.Certificate.SharedKeys.v08697, maskMove21), (EN.Certificate.SharedKeys.v09117, maskMove22), (EN.Certificate.SharedKeys.v12048, maskMove23), (EN.Certificate.SharedKeys.v12295, maskMove24), (EN.Certificate.SharedKeys.v12345, maskMove25), (EN.Certificate.SharedKeys.v12524, maskMove26), (EN.Certificate.SharedKeys.v12603, maskMove27), (EN.Certificate.SharedKeys.v12552, maskMove28), (EN.Certificate.SharedKeys.v12681, maskMove29), (EN.Certificate.SharedKeys.v12977, maskMove30), (EN.Certificate.SharedKeys.v13336, maskMove31)]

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
  replayPatternAt 3 ⟨185, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-1155081) 67108864, #[(⟨5, 185, 0, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 663, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5911, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01883, maskMove15), (EN.Certificate.SharedKeys.v04762, maskMove32), (EN.Certificate.SharedKeys.v06093, maskMove17), (EN.Certificate.SharedKeys.v07106, maskMove33), (EN.Certificate.SharedKeys.v08683, maskMove19), (EN.Certificate.SharedKeys.v07139, maskMove34), (EN.Certificate.SharedKeys.v08697, maskMove21), (EN.Certificate.SharedKeys.v11958, maskMove35), (EN.Certificate.SharedKeys.v12048, maskMove23), (EN.Certificate.SharedKeys.v07228, maskMove36), (EN.Certificate.SharedKeys.v12345, maskMove25), (EN.Certificate.SharedKeys.v09815, maskMove37), (EN.Certificate.SharedKeys.v12603, maskMove27), (EN.Certificate.SharedKeys.v09913, maskMove38), (EN.Certificate.SharedKeys.v12681, maskMove29), (EN.Certificate.SharedKeys.v13069, maskMove39), (EN.Certificate.SharedKeys.v13336, maskMove31)]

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
  replayPatternAt 3 ⟨185, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-971825) 33554432, #[(⟨5, 185, 0, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 694, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5948, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01882, maskMove15), (EN.Certificate.SharedKeys.v05092, maskMove40), (EN.Certificate.SharedKeys.v06234, maskMove18), (EN.Certificate.SharedKeys.v07106, maskMove33), (EN.Certificate.SharedKeys.v08683, maskMove19), (EN.Certificate.SharedKeys.v08562, maskMove41), (EN.Certificate.SharedKeys.v09117, maskMove22), (EN.Certificate.SharedKeys.v11958, maskMove35), (EN.Certificate.SharedKeys.v12048, maskMove23), (EN.Certificate.SharedKeys.v09515, maskMove42), (EN.Certificate.SharedKeys.v12524, maskMove26), (EN.Certificate.SharedKeys.v09815, maskMove37), (EN.Certificate.SharedKeys.v12603, maskMove27), (EN.Certificate.SharedKeys.v12760, maskMove43), (EN.Certificate.SharedKeys.v12977, maskMove30), (EN.Certificate.SharedKeys.v13069, maskMove39), (EN.Certificate.SharedKeys.v13336, maskMove31)]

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
  replayPatternAt 3 ⟨185, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-220573) 8388608, #[(⟨5, 185, 0, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 4, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5948, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01881, maskMove15), (EN.Certificate.SharedKeys.v05190, maskMove44), (EN.Certificate.SharedKeys.v06255, maskMove20), (EN.Certificate.SharedKeys.v07139, maskMove34), (EN.Certificate.SharedKeys.v08697, maskMove21), (EN.Certificate.SharedKeys.v08562, maskMove41), (EN.Certificate.SharedKeys.v09117, maskMove22), (EN.Certificate.SharedKeys.v11958, maskMove35), (EN.Certificate.SharedKeys.v12048, maskMove23), (EN.Certificate.SharedKeys.v09543, maskMove45), (EN.Certificate.SharedKeys.v12552, maskMove28), (EN.Certificate.SharedKeys.v09913, maskMove38), (EN.Certificate.SharedKeys.v12681, maskMove29), (EN.Certificate.SharedKeys.v12760, maskMove43), (EN.Certificate.SharedKeys.v12977, maskMove30), (EN.Certificate.SharedKeys.v13069, maskMove39), (EN.Certificate.SharedKeys.v13336, maskMove31)]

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
  replayPatternAt 3 ⟨185, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-1856875) 67108864, #[(⟨5, 185, 0, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 4, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 760, 5, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5907, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5911, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1881, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5948, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01880, maskMove15), (EN.Certificate.SharedKeys.v06039, maskMove46), (EN.Certificate.SharedKeys.v12295, maskMove24), (EN.Certificate.SharedKeys.v07228, maskMove36), (EN.Certificate.SharedKeys.v12345, maskMove25), (EN.Certificate.SharedKeys.v09515, maskMove42), (EN.Certificate.SharedKeys.v12524, maskMove26), (EN.Certificate.SharedKeys.v09815, maskMove37), (EN.Certificate.SharedKeys.v12603, maskMove27), (EN.Certificate.SharedKeys.v09543, maskMove45), (EN.Certificate.SharedKeys.v12552, maskMove28), (EN.Certificate.SharedKeys.v09913, maskMove38), (EN.Certificate.SharedKeys.v12681, maskMove29), (EN.Certificate.SharedKeys.v12760, maskMove43), (EN.Certificate.SharedKeys.v12977, maskMove30), (EN.Certificate.SharedKeys.v13069, maskMove39), (EN.Certificate.SharedKeys.v13336, maskMove31)]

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
  replayPatternAt 4 ⟨633, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (3181679) 67108864, #[(⟨6, 633, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2297, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39539, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39541, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39667, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39541, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39667, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39673, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39923, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40499, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04508, maskMove16), (EN.Certificate.SharedKeys.v16142, maskMove47), (EN.Certificate.SharedKeys.v16530, maskMove48), (EN.Certificate.SharedKeys.v16553, maskMove49), (EN.Certificate.SharedKeys.v17789, maskMove50), (EN.Certificate.SharedKeys.v16556, maskMove51), (EN.Certificate.SharedKeys.v17791, maskMove52), (EN.Certificate.SharedKeys.v17855, maskMove53), (EN.Certificate.SharedKeys.v21576, maskMove54), (EN.Certificate.SharedKeys.v21695, maskMove55), (EN.Certificate.SharedKeys.v22121, maskMove56), (EN.Certificate.SharedKeys.v22195, maskMove57), (EN.Certificate.SharedKeys.v22770, maskMove58), (EN.Certificate.SharedKeys.v22197, maskMove59), (EN.Certificate.SharedKeys.v22771, maskMove60), (EN.Certificate.SharedKeys.v22930, maskMove61), (EN.Certificate.SharedKeys.v23295, maskMove62), (EN.Certificate.SharedKeys.v21695, maskMove63), (EN.Certificate.SharedKeys.v22121, maskMove64), (EN.Certificate.SharedKeys.v22195, maskMove65), (EN.Certificate.SharedKeys.v22770, maskMove66), (EN.Certificate.SharedKeys.v22197, maskMove67), (EN.Certificate.SharedKeys.v22771, maskMove68), (EN.Certificate.SharedKeys.v22930, maskMove69), (EN.Certificate.SharedKeys.v23295, maskMove70), (EN.Certificate.SharedKeys.v23510, maskMove71), (EN.Certificate.SharedKeys.v23636, maskMove72), (EN.Certificate.SharedKeys.v23675, maskMove73), (EN.Certificate.SharedKeys.v23762, maskMove74), (EN.Certificate.SharedKeys.v23677, maskMove75), (EN.Certificate.SharedKeys.v23763, maskMove76), (EN.Certificate.SharedKeys.v23827, maskMove77), (EN.Certificate.SharedKeys.v23903, maskMove78)]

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
  replayPatternAt 4 ⟨633, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-1598821) 67108864, #[(⟨6, 633, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39409, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39539, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39666, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39667, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39666, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39667, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39922, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39923, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40562, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04507, maskMove16), (EN.Certificate.SharedKeys.v16400, maskMove79), (EN.Certificate.SharedKeys.v16530, maskMove48), (EN.Certificate.SharedKeys.v17734, maskMove80), (EN.Certificate.SharedKeys.v17789, maskMove50), (EN.Certificate.SharedKeys.v17735, maskMove81), (EN.Certificate.SharedKeys.v17791, maskMove52), (EN.Certificate.SharedKeys.v21560, maskMove82), (EN.Certificate.SharedKeys.v21576, maskMove54), (EN.Certificate.SharedKeys.v22084, maskMove83), (EN.Certificate.SharedKeys.v22121, maskMove56), (EN.Certificate.SharedKeys.v22715, maskMove84), (EN.Certificate.SharedKeys.v22770, maskMove58), (EN.Certificate.SharedKeys.v22716, maskMove85), (EN.Certificate.SharedKeys.v22771, maskMove60), (EN.Certificate.SharedKeys.v23247, maskMove86), (EN.Certificate.SharedKeys.v23295, maskMove62), (EN.Certificate.SharedKeys.v22084, maskMove87), (EN.Certificate.SharedKeys.v22121, maskMove64), (EN.Certificate.SharedKeys.v22715, maskMove88), (EN.Certificate.SharedKeys.v22770, maskMove66), (EN.Certificate.SharedKeys.v22716, maskMove89), (EN.Certificate.SharedKeys.v22771, maskMove68), (EN.Certificate.SharedKeys.v23247, maskMove90), (EN.Certificate.SharedKeys.v23295, maskMove70), (EN.Certificate.SharedKeys.v23615, maskMove91), (EN.Certificate.SharedKeys.v23636, maskMove72), (EN.Certificate.SharedKeys.v23714, maskMove92), (EN.Certificate.SharedKeys.v23762, maskMove74), (EN.Certificate.SharedKeys.v23715, maskMove93), (EN.Certificate.SharedKeys.v23763, maskMove76), (EN.Certificate.SharedKeys.v23861, maskMove94), (EN.Certificate.SharedKeys.v23903, maskMove78)]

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
  replayPatternAt 4 ⟨633, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-163443) 8388608, #[(⟨6, 633, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 2546, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39409, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39541, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39666, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39667, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39672, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39673, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39922, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39923, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40564, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04506, maskMove16), (EN.Certificate.SharedKeys.v16417, maskMove95), (EN.Certificate.SharedKeys.v16553, maskMove49), (EN.Certificate.SharedKeys.v17734, maskMove80), (EN.Certificate.SharedKeys.v17789, maskMove50), (EN.Certificate.SharedKeys.v17770, maskMove96), (EN.Certificate.SharedKeys.v17855, maskMove53), (EN.Certificate.SharedKeys.v21560, maskMove82), (EN.Certificate.SharedKeys.v21576, maskMove54), (EN.Certificate.SharedKeys.v22150, maskMove97), (EN.Certificate.SharedKeys.v22195, maskMove57), (EN.Certificate.SharedKeys.v22715, maskMove84), (EN.Certificate.SharedKeys.v22770, maskMove58), (EN.Certificate.SharedKeys.v22891, maskMove98), (EN.Certificate.SharedKeys.v22930, maskMove61), (EN.Certificate.SharedKeys.v23247, maskMove86), (EN.Certificate.SharedKeys.v23295, maskMove62), (EN.Certificate.SharedKeys.v22150, maskMove99), (EN.Certificate.SharedKeys.v22195, maskMove65), (EN.Certificate.SharedKeys.v22715, maskMove88), (EN.Certificate.SharedKeys.v22770, maskMove66), (EN.Certificate.SharedKeys.v22891, maskMove100), (EN.Certificate.SharedKeys.v22930, maskMove69), (EN.Certificate.SharedKeys.v23247, maskMove90), (EN.Certificate.SharedKeys.v23295, maskMove70), (EN.Certificate.SharedKeys.v23652, maskMove101), (EN.Certificate.SharedKeys.v23675, maskMove73), (EN.Certificate.SharedKeys.v23714, maskMove92), (EN.Certificate.SharedKeys.v23762, maskMove74), (EN.Certificate.SharedKeys.v23793, maskMove102), (EN.Certificate.SharedKeys.v23827, maskMove77), (EN.Certificate.SharedKeys.v23861, maskMove94), (EN.Certificate.SharedKeys.v23903, maskMove78)]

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
  replayPatternAt 4 ⟨633, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-351263) 67108864, #[(⟨6, 633, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 0, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2546, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39409, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39541, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39666, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39667, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39672, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39673, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39922, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39923, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40564, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04505, maskMove16), (EN.Certificate.SharedKeys.v16420, maskMove103), (EN.Certificate.SharedKeys.v16556, maskMove51), (EN.Certificate.SharedKeys.v17735, maskMove81), (EN.Certificate.SharedKeys.v17791, maskMove52), (EN.Certificate.SharedKeys.v17770, maskMove96), (EN.Certificate.SharedKeys.v17855, maskMove53), (EN.Certificate.SharedKeys.v21560, maskMove82), (EN.Certificate.SharedKeys.v21576, maskMove54), (EN.Certificate.SharedKeys.v22152, maskMove104), (EN.Certificate.SharedKeys.v22197, maskMove59), (EN.Certificate.SharedKeys.v22716, maskMove85), (EN.Certificate.SharedKeys.v22771, maskMove60), (EN.Certificate.SharedKeys.v22891, maskMove98), (EN.Certificate.SharedKeys.v22930, maskMove61), (EN.Certificate.SharedKeys.v23247, maskMove86), (EN.Certificate.SharedKeys.v23295, maskMove62), (EN.Certificate.SharedKeys.v22152, maskMove105), (EN.Certificate.SharedKeys.v22197, maskMove67), (EN.Certificate.SharedKeys.v22716, maskMove89), (EN.Certificate.SharedKeys.v22771, maskMove68), (EN.Certificate.SharedKeys.v22891, maskMove100), (EN.Certificate.SharedKeys.v22930, maskMove69), (EN.Certificate.SharedKeys.v23247, maskMove90), (EN.Certificate.SharedKeys.v23295, maskMove70), (EN.Certificate.SharedKeys.v23654, maskMove106), (EN.Certificate.SharedKeys.v23677, maskMove75), (EN.Certificate.SharedKeys.v23715, maskMove93), (EN.Certificate.SharedKeys.v23763, maskMove76), (EN.Certificate.SharedKeys.v23793, maskMove102), (EN.Certificate.SharedKeys.v23827, maskMove77), (EN.Certificate.SharedKeys.v23861, maskMove94), (EN.Certificate.SharedKeys.v23903, maskMove78)]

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
  replayPatternAt 4 ⟨633, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-879895) 33554432, #[(⟨6, 633, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39459, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40562, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04504, maskMove107), (EN.Certificate.SharedKeys.v21630, maskMove108), (EN.Certificate.SharedKeys.v21695, maskMove55), (EN.Certificate.SharedKeys.v22084, maskMove83), (EN.Certificate.SharedKeys.v22121, maskMove56), (EN.Certificate.SharedKeys.v22150, maskMove97), (EN.Certificate.SharedKeys.v22195, maskMove57), (EN.Certificate.SharedKeys.v22715, maskMove84), (EN.Certificate.SharedKeys.v22770, maskMove58), (EN.Certificate.SharedKeys.v22152, maskMove104), (EN.Certificate.SharedKeys.v22197, maskMove59), (EN.Certificate.SharedKeys.v22716, maskMove85), (EN.Certificate.SharedKeys.v22771, maskMove60), (EN.Certificate.SharedKeys.v22891, maskMove98), (EN.Certificate.SharedKeys.v22930, maskMove61), (EN.Certificate.SharedKeys.v23247, maskMove86), (EN.Certificate.SharedKeys.v23295, maskMove62), (EN.Certificate.SharedKeys.v23485, maskMove109), (EN.Certificate.SharedKeys.v23510, maskMove71), (EN.Certificate.SharedKeys.v23615, maskMove91), (EN.Certificate.SharedKeys.v23636, maskMove72), (EN.Certificate.SharedKeys.v23652, maskMove101), (EN.Certificate.SharedKeys.v23675, maskMove73), (EN.Certificate.SharedKeys.v23714, maskMove92), (EN.Certificate.SharedKeys.v23762, maskMove74), (EN.Certificate.SharedKeys.v23654, maskMove106), (EN.Certificate.SharedKeys.v23677, maskMove75), (EN.Certificate.SharedKeys.v23715, maskMove93), (EN.Certificate.SharedKeys.v23763, maskMove76), (EN.Certificate.SharedKeys.v23793, maskMove102), (EN.Certificate.SharedKeys.v23827, maskMove77), (EN.Certificate.SharedKeys.v23861, maskMove94), (EN.Certificate.SharedKeys.v23903, maskMove78)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowMaskMovesOK pattern12 sizeOK12 4 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-879895) 33554432, #[(⟨6, 633, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39459, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40562, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 3), (1, 2), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-59555) 33554432, #[(⟨4, 15, 2, 3, #[0, 0, 0, 2]⟩, 1), (⟨4, 15, 2, 3, #[0, 0, 0, 3]⟩, -1), (⟨5, 185, 0, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨5, 207, 0, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 221, 2, 6, #[0, 0, 0, 2, 0]⟩, -2), (⟨5, 223, 2, 6, #[0, 0, 0, 2, 0]⟩, -2), (⟨5, 254, 3, 7, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 3, 7, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00425, maskMove0), (EN.Certificate.SharedKeys.v01900, maskMove110), (EN.Certificate.SharedKeys.v02487, maskMove111), (EN.Certificate.SharedKeys.v02680, maskMove11), (EN.Certificate.SharedKeys.v02984, maskMove6), (EN.Certificate.SharedKeys.v02680, maskMove14), (EN.Certificate.SharedKeys.v02984, maskMove112), (EN.Certificate.SharedKeys.v03248, maskMove12), (EN.Certificate.SharedKeys.v03494, maskMove8)]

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
  replayPatternAt 2 ⟨15, (0, 3), (1, 2), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (2869) 262144, #[(⟨4, 15, 2, 3, #[0, 0, 0, 2]⟩, 1), (⟨4, 15, 2, 3, #[1, 0, 0, 2]⟩, -1), (⟨5, 31, 2, 4, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 207, 0, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨5, 63, 3, 4, #[0, 0, 0, 0, 2]⟩, -2), (⟨5, 223, 2, 6, #[0, 0, 0, 2, 0]⟩, -2), (⟨5, 191, 3, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 3, 7, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00437, maskMove0), (EN.Certificate.SharedKeys.v00974, maskMove1), (EN.Certificate.SharedKeys.v01638, maskMove2), (EN.Certificate.SharedKeys.v01638, maskMove3), (EN.Certificate.SharedKeys.v02374, maskMove4), (EN.Certificate.SharedKeys.v02487, maskMove111), (EN.Certificate.SharedKeys.v02984, maskMove6), (EN.Certificate.SharedKeys.v02984, maskMove112), (EN.Certificate.SharedKeys.v03494, maskMove8)]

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

end EN.Certificate.ReplayDegreeRows.Rows03344
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03360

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
  witness := ⟨#[0, 1, 4, 3, 2], #[0, 1, 4, 3, 2]⟩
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
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 19065
  destination := 5941
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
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
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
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
  witness := ⟨#[4, 0, 2, 3, 1, 5], #[1, 4, 2, 3, 0, 5]⟩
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
  witness := ⟨#[4, 0, 1, 5, 2, 3], #[1, 2, 4, 5, 0, 3]⟩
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
  witness := ⟨#[4, 0, 5, 1, 2, 3], #[1, 3, 4, 5, 0, 2]⟩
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
  level := 4
  source := 17017
  destination := 5907
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove104 : CheckedMaskMove where
  level := 4
  source := 19065
  destination := 5941
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove105 : CheckedMaskMove where
  level := 4
  source := 19321
  destination := 5943
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove106 : CheckedMaskMove where
  level := 4
  source := 25209
  destination := 5941
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove107 : CheckedMaskMove where
  level := 4
  source := 25465
  destination := 5943
  witness := ⟨#[1, 2, 4, 3, 5, 0], #[5, 0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove108 : CheckedMaskMove where
  level := 4
  source := 19049
  destination := 1881
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 2 ⟨15, (0, 3), (1, 2), #[0, 0, 0, 2]⟩
    (ReplayMin.Minimum4.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (2694389) 67108864, #[(⟨4, 15, 2, 3, #[0, 0, 0, 2]⟩, 1), (⟨4, 15, 2, 3, #[0, 0, 1, 2]⟩, -1), (⟨5, 59, 1, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 221, 2, 6, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 63, 3, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 2, 6, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 187, 3, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 254, 3, 7, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 191, 3, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 3, 7, #[0, 0, 0, 0, 2]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v00428, maskMove0), (EN.Certificate.SharedKeys.v01222, maskMove1), (EN.Certificate.SharedKeys.v01638, maskMove2), (EN.Certificate.SharedKeys.v02167, maskMove3), (EN.Certificate.SharedKeys.v02374, maskMove4), (EN.Certificate.SharedKeys.v02680, maskMove5), (EN.Certificate.SharedKeys.v02984, maskMove6), (EN.Certificate.SharedKeys.v03248, maskMove7), (EN.Certificate.SharedKeys.v03494, maskMove8)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowMaskMovesOK pattern0 sizeOK0 1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (2694389) 67108864, #[(⟨4, 15, 2, 3, #[0, 0, 0, 2]⟩, 1), (⟨4, 15, 2, 3, #[0, 0, 1, 2]⟩, -1), (⟨5, 59, 1, 5, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 221, 2, 6, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 63, 3, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 223, 2, 6, #[0, 0, 0, 2, 0]⟩, -1), (⟨5, 187, 3, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 254, 3, 7, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 191, 3, 4, #[0, 0, 0, 0, 2]⟩, -1), (⟨5, 255, 3, 7, #[0, 0, 0, 0, 2]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-4575327) 67108864, #[(⟨5, 185, 0, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 7, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1781, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1788, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5941, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 5943, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 5949, 5, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01900, maskMove9), (EN.Certificate.SharedKeys.v04513, maskMove10), (EN.Certificate.SharedKeys.v06105, maskMove11), (EN.Certificate.SharedKeys.v06241, maskMove12), (EN.Certificate.SharedKeys.v08711, maskMove13), (EN.Certificate.SharedKeys.v06241, maskMove14), (EN.Certificate.SharedKeys.v08711, maskMove15), (EN.Certificate.SharedKeys.v09110, maskMove16), (EN.Certificate.SharedKeys.v12061, maskMove17), (EN.Certificate.SharedKeys.v12325, maskMove18), (EN.Certificate.SharedKeys.v12387, maskMove19), (EN.Certificate.SharedKeys.v12562, maskMove20), (EN.Certificate.SharedKeys.v12692, maskMove21), (EN.Certificate.SharedKeys.v12562, maskMove22), (EN.Certificate.SharedKeys.v12692, maskMove23), (EN.Certificate.SharedKeys.v12983, maskMove24), (EN.Certificate.SharedKeys.v13342, maskMove25)]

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
  replayPatternAt 3 ⟨185, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-176425) 8388608, #[(⟨5, 185, 0, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 663, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1781, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5873, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5911, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5943, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 5950, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 5, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01899, maskMove9), (EN.Certificate.SharedKeys.v04780, maskMove26), (EN.Certificate.SharedKeys.v06105, maskMove11), (EN.Certificate.SharedKeys.v07146, maskMove27), (EN.Certificate.SharedKeys.v08711, maskMove13), (EN.Certificate.SharedKeys.v07146, maskMove28), (EN.Certificate.SharedKeys.v08711, maskMove15), (EN.Certificate.SharedKeys.v11964, maskMove29), (EN.Certificate.SharedKeys.v12061, maskMove17), (EN.Certificate.SharedKeys.v07271, maskMove30), (EN.Certificate.SharedKeys.v12387, maskMove19), (EN.Certificate.SharedKeys.v09927, maskMove31), (EN.Certificate.SharedKeys.v12692, maskMove21), (EN.Certificate.SharedKeys.v09927, maskMove32), (EN.Certificate.SharedKeys.v12692, maskMove23), (EN.Certificate.SharedKeys.v13122, maskMove33), (EN.Certificate.SharedKeys.v13342, maskMove25)]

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
  replayPatternAt 3 ⟨185, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-40193) 8388608, #[(⟨5, 185, 0, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5948, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 5, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 5, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01898, maskMove34), (EN.Certificate.SharedKeys.v05127, maskMove35), (EN.Certificate.SharedKeys.v06241, maskMove12), (EN.Certificate.SharedKeys.v07146, maskMove27), (EN.Certificate.SharedKeys.v08711, maskMove13), (EN.Certificate.SharedKeys.v08555, maskMove36), (EN.Certificate.SharedKeys.v09110, maskMove16), (EN.Certificate.SharedKeys.v11964, maskMove29), (EN.Certificate.SharedKeys.v12061, maskMove17), (EN.Certificate.SharedKeys.v09555, maskMove37), (EN.Certificate.SharedKeys.v12562, maskMove20), (EN.Certificate.SharedKeys.v09927, maskMove31), (EN.Certificate.SharedKeys.v12692, maskMove21), (EN.Certificate.SharedKeys.v12813, maskMove38), (EN.Certificate.SharedKeys.v12983, maskMove24), (EN.Certificate.SharedKeys.v13122, maskMove33), (EN.Certificate.SharedKeys.v13342, maskMove25)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowMaskMovesOK pattern4 sizeOK4 2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-40193) 8388608, #[(⟨5, 185, 0, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 0, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5941, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5948, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 5, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 5, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 1), (2, 3), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-2746689) 67108864, #[(⟨5, 185, 0, 7, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 0, 7, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 760, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5907, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 926, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5911, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5941, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1885, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5943, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 5948, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 5, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 4, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 5, 12, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01897, maskMove9), (EN.Certificate.SharedKeys.v06059, maskMove39), (EN.Certificate.SharedKeys.v12325, maskMove18), (EN.Certificate.SharedKeys.v07271, maskMove30), (EN.Certificate.SharedKeys.v12387, maskMove19), (EN.Certificate.SharedKeys.v09555, maskMove37), (EN.Certificate.SharedKeys.v12562, maskMove20), (EN.Certificate.SharedKeys.v09927, maskMove31), (EN.Certificate.SharedKeys.v12692, maskMove21), (EN.Certificate.SharedKeys.v09555, maskMove40), (EN.Certificate.SharedKeys.v12562, maskMove22), (EN.Certificate.SharedKeys.v09927, maskMove32), (EN.Certificate.SharedKeys.v12692, maskMove23), (EN.Certificate.SharedKeys.v12813, maskMove38), (EN.Certificate.SharedKeys.v12983, maskMove24), (EN.Certificate.SharedKeys.v13122, maskMove33), (EN.Certificate.SharedKeys.v13342, maskMove25)]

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
  replayPatternAt 4 ⟨633, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (143303) 16777216, #[(⟨6, 633, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2297, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6645, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6652, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39539, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39541, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39667, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39673, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39923, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40499, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40567, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40573, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04513, maskMove10), (EN.Certificate.SharedKeys.v16143, maskMove41), (EN.Certificate.SharedKeys.v16532, maskMove42), (EN.Certificate.SharedKeys.v16554, maskMove43), (EN.Certificate.SharedKeys.v17793, maskMove44), (EN.Certificate.SharedKeys.v16554, maskMove45), (EN.Certificate.SharedKeys.v17793, maskMove46), (EN.Certificate.SharedKeys.v17854, maskMove47), (EN.Certificate.SharedKeys.v21578, maskMove48), (EN.Certificate.SharedKeys.v21696, maskMove49), (EN.Certificate.SharedKeys.v22122, maskMove50), (EN.Certificate.SharedKeys.v22196, maskMove51), (EN.Certificate.SharedKeys.v22772, maskMove52), (EN.Certificate.SharedKeys.v22196, maskMove53), (EN.Certificate.SharedKeys.v22772, maskMove54), (EN.Certificate.SharedKeys.v22929, maskMove55), (EN.Certificate.SharedKeys.v23296, maskMove56), (EN.Certificate.SharedKeys.v21696, maskMove57), (EN.Certificate.SharedKeys.v22122, maskMove58), (EN.Certificate.SharedKeys.v22196, maskMove59), (EN.Certificate.SharedKeys.v22772, maskMove60), (EN.Certificate.SharedKeys.v22196, maskMove61), (EN.Certificate.SharedKeys.v22772, maskMove62), (EN.Certificate.SharedKeys.v22929, maskMove63), (EN.Certificate.SharedKeys.v23296, maskMove64), (EN.Certificate.SharedKeys.v23511, maskMove65), (EN.Certificate.SharedKeys.v23637, maskMove66), (EN.Certificate.SharedKeys.v23676, maskMove67), (EN.Certificate.SharedKeys.v23764, maskMove68), (EN.Certificate.SharedKeys.v23676, maskMove69), (EN.Certificate.SharedKeys.v23764, maskMove70), (EN.Certificate.SharedKeys.v23828, maskMove71), (EN.Certificate.SharedKeys.v23904, maskMove72)]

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
  replayPatternAt 4 ⟨633, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-146493) 33554432, #[(⟨6, 633, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6645, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39409, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39539, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39666, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39667, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39922, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39923, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40562, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40567, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40574, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04512, maskMove10), (EN.Certificate.SharedKeys.v16402, maskMove73), (EN.Certificate.SharedKeys.v16532, maskMove42), (EN.Certificate.SharedKeys.v17736, maskMove74), (EN.Certificate.SharedKeys.v17793, maskMove44), (EN.Certificate.SharedKeys.v17736, maskMove75), (EN.Certificate.SharedKeys.v17793, maskMove46), (EN.Certificate.SharedKeys.v21561, maskMove76), (EN.Certificate.SharedKeys.v21578, maskMove48), (EN.Certificate.SharedKeys.v22085, maskMove77), (EN.Certificate.SharedKeys.v22122, maskMove50), (EN.Certificate.SharedKeys.v22717, maskMove78), (EN.Certificate.SharedKeys.v22772, maskMove52), (EN.Certificate.SharedKeys.v22717, maskMove79), (EN.Certificate.SharedKeys.v22772, maskMove54), (EN.Certificate.SharedKeys.v23248, maskMove80), (EN.Certificate.SharedKeys.v23296, maskMove56), (EN.Certificate.SharedKeys.v22085, maskMove81), (EN.Certificate.SharedKeys.v22122, maskMove58), (EN.Certificate.SharedKeys.v22717, maskMove82), (EN.Certificate.SharedKeys.v22772, maskMove60), (EN.Certificate.SharedKeys.v22717, maskMove83), (EN.Certificate.SharedKeys.v22772, maskMove62), (EN.Certificate.SharedKeys.v23248, maskMove84), (EN.Certificate.SharedKeys.v23296, maskMove64), (EN.Certificate.SharedKeys.v23616, maskMove85), (EN.Certificate.SharedKeys.v23637, maskMove66), (EN.Certificate.SharedKeys.v23716, maskMove86), (EN.Certificate.SharedKeys.v23764, maskMove68), (EN.Certificate.SharedKeys.v23716, maskMove87), (EN.Certificate.SharedKeys.v23764, maskMove70), (EN.Certificate.SharedKeys.v23862, maskMove88), (EN.Certificate.SharedKeys.v23904, maskMove72)]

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
  replayPatternAt 4 ⟨633, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-486311) 67108864, #[(⟨6, 633, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2546, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39409, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39541, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39666, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39667, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39672, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39673, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39922, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39923, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40564, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04511, maskMove89), (EN.Certificate.SharedKeys.v16418, maskMove90), (EN.Certificate.SharedKeys.v16554, maskMove43), (EN.Certificate.SharedKeys.v17736, maskMove74), (EN.Certificate.SharedKeys.v17793, maskMove44), (EN.Certificate.SharedKeys.v17769, maskMove91), (EN.Certificate.SharedKeys.v17854, maskMove47), (EN.Certificate.SharedKeys.v21561, maskMove76), (EN.Certificate.SharedKeys.v21578, maskMove48), (EN.Certificate.SharedKeys.v22151, maskMove92), (EN.Certificate.SharedKeys.v22196, maskMove51), (EN.Certificate.SharedKeys.v22717, maskMove78), (EN.Certificate.SharedKeys.v22772, maskMove52), (EN.Certificate.SharedKeys.v22890, maskMove93), (EN.Certificate.SharedKeys.v22929, maskMove55), (EN.Certificate.SharedKeys.v23248, maskMove80), (EN.Certificate.SharedKeys.v23296, maskMove56), (EN.Certificate.SharedKeys.v22151, maskMove94), (EN.Certificate.SharedKeys.v22196, maskMove59), (EN.Certificate.SharedKeys.v22717, maskMove82), (EN.Certificate.SharedKeys.v22772, maskMove60), (EN.Certificate.SharedKeys.v22890, maskMove95), (EN.Certificate.SharedKeys.v22929, maskMove63), (EN.Certificate.SharedKeys.v23248, maskMove84), (EN.Certificate.SharedKeys.v23296, maskMove64), (EN.Certificate.SharedKeys.v23653, maskMove96), (EN.Certificate.SharedKeys.v23676, maskMove67), (EN.Certificate.SharedKeys.v23716, maskMove86), (EN.Certificate.SharedKeys.v23764, maskMove68), (EN.Certificate.SharedKeys.v23794, maskMove97), (EN.Certificate.SharedKeys.v23828, maskMove71), (EN.Certificate.SharedKeys.v23862, maskMove88), (EN.Certificate.SharedKeys.v23904, maskMove72)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowMaskMovesOK pattern9 sizeOK9 2 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-486311) 67108864, #[(⟨6, 633, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2546, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39409, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39541, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39666, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39667, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39672, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39673, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39922, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39923, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40564, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨633, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-452457) 33554432, #[(⟨6, 633, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39459, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39541, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39666, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39667, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39672, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40562, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40565, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40566, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40567, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40572, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04510, maskMove98), (EN.Certificate.SharedKeys.v21631, maskMove99), (EN.Certificate.SharedKeys.v21696, maskMove49), (EN.Certificate.SharedKeys.v22085, maskMove77), (EN.Certificate.SharedKeys.v22122, maskMove50), (EN.Certificate.SharedKeys.v22151, maskMove92), (EN.Certificate.SharedKeys.v22196, maskMove51), (EN.Certificate.SharedKeys.v22717, maskMove78), (EN.Certificate.SharedKeys.v22772, maskMove52), (EN.Certificate.SharedKeys.v22151, maskMove100), (EN.Certificate.SharedKeys.v22196, maskMove53), (EN.Certificate.SharedKeys.v22717, maskMove79), (EN.Certificate.SharedKeys.v22772, maskMove54), (EN.Certificate.SharedKeys.v22890, maskMove93), (EN.Certificate.SharedKeys.v22929, maskMove55), (EN.Certificate.SharedKeys.v23248, maskMove80), (EN.Certificate.SharedKeys.v23296, maskMove56), (EN.Certificate.SharedKeys.v23486, maskMove101), (EN.Certificate.SharedKeys.v23511, maskMove65), (EN.Certificate.SharedKeys.v23616, maskMove85), (EN.Certificate.SharedKeys.v23637, maskMove66), (EN.Certificate.SharedKeys.v23653, maskMove96), (EN.Certificate.SharedKeys.v23676, maskMove67), (EN.Certificate.SharedKeys.v23716, maskMove86), (EN.Certificate.SharedKeys.v23764, maskMove68), (EN.Certificate.SharedKeys.v23653, maskMove102), (EN.Certificate.SharedKeys.v23676, maskMove69), (EN.Certificate.SharedKeys.v23716, maskMove87), (EN.Certificate.SharedKeys.v23764, maskMove70), (EN.Certificate.SharedKeys.v23794, maskMove97), (EN.Certificate.SharedKeys.v23828, maskMove71), (EN.Certificate.SharedKeys.v23862, maskMove88), (EN.Certificate.SharedKeys.v23904, maskMove72)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowMaskMovesOK pattern11 sizeOK11 4 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-452457) 33554432, #[(⟨6, 633, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39459, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39541, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39666, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39667, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39672, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40562, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40565, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40566, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40567, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40572, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-1010831) 16777216, #[(⟨5, 185, 3, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 3, 3, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1781, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1788, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5941, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5943, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 5949, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01916, maskMove9), (EN.Certificate.SharedKeys.v04519, maskMove10), (EN.Certificate.SharedKeys.v06142, maskMove11), (EN.Certificate.SharedKeys.v06304, maskMove12), (EN.Certificate.SharedKeys.v08767, maskMove13), (EN.Certificate.SharedKeys.v06304, maskMove14), (EN.Certificate.SharedKeys.v08767, maskMove15), (EN.Certificate.SharedKeys.v09129, maskMove16), (EN.Certificate.SharedKeys.v12066, maskMove17), (EN.Certificate.SharedKeys.v12291, maskMove103), (EN.Certificate.SharedKeys.v12438, maskMove19), (EN.Certificate.SharedKeys.v12572, maskMove104), (EN.Certificate.SharedKeys.v12740, maskMove105), (EN.Certificate.SharedKeys.v12572, maskMove106), (EN.Certificate.SharedKeys.v12740, maskMove107), (EN.Certificate.SharedKeys.v12989, maskMove24), (EN.Certificate.SharedKeys.v13348, maskMove25)]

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
  replayPatternAt 3 ⟨185, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-271845) 33554432, #[(⟨5, 185, 3, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 3, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 663, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1781, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 5873, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5911, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5943, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 5950, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01915, maskMove9), (EN.Certificate.SharedKeys.v04838, maskMove26), (EN.Certificate.SharedKeys.v06142, maskMove11), (EN.Certificate.SharedKeys.v07212, maskMove27), (EN.Certificate.SharedKeys.v08767, maskMove13), (EN.Certificate.SharedKeys.v07212, maskMove28), (EN.Certificate.SharedKeys.v08767, maskMove15), (EN.Certificate.SharedKeys.v11969, maskMove29), (EN.Certificate.SharedKeys.v12066, maskMove17), (EN.Certificate.SharedKeys.v07277, maskMove30), (EN.Certificate.SharedKeys.v12438, maskMove19), (EN.Certificate.SharedKeys.v10046, maskMove31), (EN.Certificate.SharedKeys.v12740, maskMove105), (EN.Certificate.SharedKeys.v10046, maskMove32), (EN.Certificate.SharedKeys.v12740, maskMove107), (EN.Certificate.SharedKeys.v13128, maskMove33), (EN.Certificate.SharedKeys.v13348, maskMove25)]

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
  replayPatternAt 3 ⟨185, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-82853) 16777216, #[(⟨5, 185, 3, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5941, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01914, maskMove34), (EN.Certificate.SharedKeys.v05197, maskMove35), (EN.Certificate.SharedKeys.v06304, maskMove12), (EN.Certificate.SharedKeys.v07212, maskMove27), (EN.Certificate.SharedKeys.v08767, maskMove13), (EN.Certificate.SharedKeys.v08575, maskMove36), (EN.Certificate.SharedKeys.v09129, maskMove16), (EN.Certificate.SharedKeys.v11969, maskMove29), (EN.Certificate.SharedKeys.v12066, maskMove17), (EN.Certificate.SharedKeys.v09603, maskMove108), (EN.Certificate.SharedKeys.v12572, maskMove104), (EN.Certificate.SharedKeys.v10046, maskMove31), (EN.Certificate.SharedKeys.v12740, maskMove105), (EN.Certificate.SharedKeys.v12819, maskMove38), (EN.Certificate.SharedKeys.v12989, maskMove24), (EN.Certificate.SharedKeys.v13128, maskMove33), (EN.Certificate.SharedKeys.v13348, maskMove25)]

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

end EN.Certificate.ReplayDegreeRows.Rows03360
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03376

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
  witness := ⟨#[3, 1, 0, 5, 2, 4], #[2, 1, 4, 0, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 19065
  destination := 5941
  witness := ⟨#[0, 3, 2, 4, 5, 1], #[0, 5, 2, 1, 3, 4]⟩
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
  witness := ⟨#[1, 2, 3, 4, 5, 0], #[5, 0, 1, 2, 3, 4]⟩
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
  witness := ⟨#[0, 2, 3, 4, 1, 5], #[0, 4, 1, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 17257
  destination := 926
  witness := ⟨#[4, 0, 2, 3, 1, 5], #[1, 4, 2, 3, 0, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 17273
  destination := 5911
  witness := ⟨#[2, 0, 1, 5, 4, 3], #[1, 2, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 25193
  destination := 1881
  witness := ⟨#[3, 1, 5, 0, 2, 4], #[3, 1, 4, 0, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 25209
  destination := 5941
  witness := ⟨#[0, 3, 4, 2, 5, 1], #[0, 5, 3, 1, 2, 4]⟩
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
  witness := ⟨#[1, 2, 4, 3, 5, 0], #[5, 0, 1, 3, 2, 4]⟩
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
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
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
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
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
  witness := ⟨#[0, 3, 2, 4, 5, 6, 1], #[0, 6, 2, 1, 3, 4, 5]⟩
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
  level := 5
  source := 526553
  destination := 39459
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 657625
  destination := 39540
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 1575129
  destination := 40498
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1706201
  destination := 40564
  witness := ⟨#[0, 3, 4, 2, 5, 6, 1], #[0, 6, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1050841
  destination := 39459
  witness := ⟨#[0, 2, 3, 4, 6, 1, 5], #[0, 5, 1, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 1181913
  destination := 39540
  witness := ⟨#[0, 3, 4, 2, 6, 5, 1], #[0, 6, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 633
  destination := 633
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 889
  destination := 761
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 8825
  destination := 762
  witness := ⟨#[0, 2, 3, 1, 5, 4], #[0, 3, 1, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 9081
  destination := 1781
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 17017
  destination := 5907
  witness := ⟨#[2, 0, 1, 5, 3, 4], #[1, 2, 0, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 19065
  destination := 5941
  witness := ⟨#[2, 1, 0, 5, 4, 3], #[2, 1, 0, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 19321
  destination := 5943
  witness := ⟨#[3, 0, 1, 5, 4, 2], #[1, 2, 5, 0, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 25209
  destination := 5941
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 25465
  destination := 5943
  witness := ⟨#[3, 0, 5, 1, 4, 2], #[1, 3, 5, 0, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 4
  source := 873
  destination := 663
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 4
  source := 9065
  destination := 923
  witness := ⟨#[2, 0, 4, 1, 3, 5], #[1, 3, 0, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-82853) 16777216, #[(⟨5, 185, 3, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 3, 3, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 694, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1780, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1881, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5941, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1885, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5948, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01914, maskMove0), (EN.Certificate.SharedKeys.v05197, maskMove1), (EN.Certificate.SharedKeys.v06304, maskMove2), (EN.Certificate.SharedKeys.v07212, maskMove3), (EN.Certificate.SharedKeys.v08767, maskMove4), (EN.Certificate.SharedKeys.v08575, maskMove5), (EN.Certificate.SharedKeys.v09129, maskMove6), (EN.Certificate.SharedKeys.v11969, maskMove7), (EN.Certificate.SharedKeys.v12066, maskMove8), (EN.Certificate.SharedKeys.v09603, maskMove9), (EN.Certificate.SharedKeys.v12572, maskMove10), (EN.Certificate.SharedKeys.v10046, maskMove11), (EN.Certificate.SharedKeys.v12740, maskMove12), (EN.Certificate.SharedKeys.v12819, maskMove13), (EN.Certificate.SharedKeys.v12989, maskMove14), (EN.Certificate.SharedKeys.v13128, maskMove15), (EN.Certificate.SharedKeys.v13348, maskMove16)]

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
  replayPatternAt 3 ⟨185, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-554407) 8388608, #[(⟨5, 185, 3, 3, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 3, 3, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 760, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5907, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5911, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1881, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 5941, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 1885, 10, 10, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5943, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -2), (⟨6, 5948, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5950, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01913, maskMove17), (EN.Certificate.SharedKeys.v05970, maskMove18), (EN.Certificate.SharedKeys.v12291, maskMove19), (EN.Certificate.SharedKeys.v07277, maskMove20), (EN.Certificate.SharedKeys.v12438, maskMove21), (EN.Certificate.SharedKeys.v09603, maskMove9), (EN.Certificate.SharedKeys.v12572, maskMove10), (EN.Certificate.SharedKeys.v10046, maskMove11), (EN.Certificate.SharedKeys.v12740, maskMove12), (EN.Certificate.SharedKeys.v09603, maskMove22), (EN.Certificate.SharedKeys.v12572, maskMove23), (EN.Certificate.SharedKeys.v10046, maskMove24), (EN.Certificate.SharedKeys.v12740, maskMove25), (EN.Certificate.SharedKeys.v12819, maskMove13), (EN.Certificate.SharedKeys.v12989, maskMove14), (EN.Certificate.SharedKeys.v13128, maskMove15), (EN.Certificate.SharedKeys.v13348, maskMove16)]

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
  replayPatternAt 4 ⟨633, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-393061) 33554432, #[(⟨6, 633, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2297, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6645, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6652, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39667, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39673, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39667, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39673, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40567, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40573, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04519, maskMove26), (EN.Certificate.SharedKeys.v16144, maskMove27), (EN.Certificate.SharedKeys.v16538, maskMove28), (EN.Certificate.SharedKeys.v16563, maskMove29), (EN.Certificate.SharedKeys.v17801, maskMove30), (EN.Certificate.SharedKeys.v16563, maskMove31), (EN.Certificate.SharedKeys.v17801, maskMove32), (EN.Certificate.SharedKeys.v17857, maskMove33), (EN.Certificate.SharedKeys.v21579, maskMove34), (EN.Certificate.SharedKeys.v21685, maskMove35), (EN.Certificate.SharedKeys.v22123, maskMove36), (EN.Certificate.SharedKeys.v22198, maskMove37), (EN.Certificate.SharedKeys.v22773, maskMove38), (EN.Certificate.SharedKeys.v22198, maskMove39), (EN.Certificate.SharedKeys.v22773, maskMove40), (EN.Certificate.SharedKeys.v22931, maskMove41), (EN.Certificate.SharedKeys.v23297, maskMove42), (EN.Certificate.SharedKeys.v21697, maskMove43), (EN.Certificate.SharedKeys.v22129, maskMove44), (EN.Certificate.SharedKeys.v22205, maskMove45), (EN.Certificate.SharedKeys.v22781, maskMove46), (EN.Certificate.SharedKeys.v22205, maskMove47), (EN.Certificate.SharedKeys.v22781, maskMove48), (EN.Certificate.SharedKeys.v22937, maskMove49), (EN.Certificate.SharedKeys.v23304, maskMove50), (EN.Certificate.SharedKeys.v23512, maskMove51), (EN.Certificate.SharedKeys.v23638, maskMove52), (EN.Certificate.SharedKeys.v23678, maskMove53), (EN.Certificate.SharedKeys.v23765, maskMove54), (EN.Certificate.SharedKeys.v23678, maskMove55), (EN.Certificate.SharedKeys.v23765, maskMove56), (EN.Certificate.SharedKeys.v23829, maskMove57), (EN.Certificate.SharedKeys.v23905, maskMove58)]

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
  replayPatternAt 4 ⟨633, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-2282857) 33554432, #[(⟨6, 633, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6645, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39409, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39667, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39922, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39667, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39922, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40562, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40567, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40574, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04518, maskMove26), (EN.Certificate.SharedKeys.v16403, maskMove59), (EN.Certificate.SharedKeys.v16538, maskMove28), (EN.Certificate.SharedKeys.v17737, maskMove60), (EN.Certificate.SharedKeys.v17801, maskMove30), (EN.Certificate.SharedKeys.v17737, maskMove61), (EN.Certificate.SharedKeys.v17801, maskMove32), (EN.Certificate.SharedKeys.v21562, maskMove62), (EN.Certificate.SharedKeys.v21579, maskMove34), (EN.Certificate.SharedKeys.v22086, maskMove63), (EN.Certificate.SharedKeys.v22123, maskMove36), (EN.Certificate.SharedKeys.v22718, maskMove64), (EN.Certificate.SharedKeys.v22773, maskMove38), (EN.Certificate.SharedKeys.v22718, maskMove65), (EN.Certificate.SharedKeys.v22773, maskMove40), (EN.Certificate.SharedKeys.v23249, maskMove66), (EN.Certificate.SharedKeys.v23297, maskMove42), (EN.Certificate.SharedKeys.v22092, maskMove67), (EN.Certificate.SharedKeys.v22129, maskMove44), (EN.Certificate.SharedKeys.v22726, maskMove68), (EN.Certificate.SharedKeys.v22781, maskMove46), (EN.Certificate.SharedKeys.v22726, maskMove69), (EN.Certificate.SharedKeys.v22781, maskMove48), (EN.Certificate.SharedKeys.v23256, maskMove70), (EN.Certificate.SharedKeys.v23304, maskMove50), (EN.Certificate.SharedKeys.v23617, maskMove71), (EN.Certificate.SharedKeys.v23638, maskMove52), (EN.Certificate.SharedKeys.v23717, maskMove72), (EN.Certificate.SharedKeys.v23765, maskMove54), (EN.Certificate.SharedKeys.v23717, maskMove73), (EN.Certificate.SharedKeys.v23765, maskMove56), (EN.Certificate.SharedKeys.v23863, maskMove74), (EN.Certificate.SharedKeys.v23905, maskMove58)]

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
  replayPatternAt 4 ⟨633, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (461087) 16777216, #[(⟨6, 633, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2546, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39409, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04517, maskMove75), (EN.Certificate.SharedKeys.v16421, maskMove76), (EN.Certificate.SharedKeys.v16563, maskMove29), (EN.Certificate.SharedKeys.v17737, maskMove60), (EN.Certificate.SharedKeys.v17801, maskMove30), (EN.Certificate.SharedKeys.v17772, maskMove77), (EN.Certificate.SharedKeys.v17857, maskMove33), (EN.Certificate.SharedKeys.v21562, maskMove62), (EN.Certificate.SharedKeys.v21579, maskMove34), (EN.Certificate.SharedKeys.v22153, maskMove78), (EN.Certificate.SharedKeys.v22198, maskMove37), (EN.Certificate.SharedKeys.v22718, maskMove64), (EN.Certificate.SharedKeys.v22773, maskMove38), (EN.Certificate.SharedKeys.v22892, maskMove79), (EN.Certificate.SharedKeys.v22931, maskMove41), (EN.Certificate.SharedKeys.v23249, maskMove66), (EN.Certificate.SharedKeys.v23297, maskMove42), (EN.Certificate.SharedKeys.v22160, maskMove80), (EN.Certificate.SharedKeys.v22205, maskMove45), (EN.Certificate.SharedKeys.v22726, maskMove68), (EN.Certificate.SharedKeys.v22781, maskMove46), (EN.Certificate.SharedKeys.v22898, maskMove81), (EN.Certificate.SharedKeys.v22937, maskMove49), (EN.Certificate.SharedKeys.v23256, maskMove70), (EN.Certificate.SharedKeys.v23304, maskMove50), (EN.Certificate.SharedKeys.v23655, maskMove82), (EN.Certificate.SharedKeys.v23678, maskMove53), (EN.Certificate.SharedKeys.v23717, maskMove72), (EN.Certificate.SharedKeys.v23765, maskMove54), (EN.Certificate.SharedKeys.v23795, maskMove83), (EN.Certificate.SharedKeys.v23829, maskMove57), (EN.Certificate.SharedKeys.v23863, maskMove74), (EN.Certificate.SharedKeys.v23905, maskMove58)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowMaskMovesOK pattern4 sizeOK4 2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (461087) 16777216, #[(⟨6, 633, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2546, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39409, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39541, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39666, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39672, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨633, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-4648497) 67108864, #[(⟨6, 633, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39459, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39541, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39666, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39667, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39672, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40562, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40565, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40566, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40567, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40572, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04516, maskMove26), (EN.Certificate.SharedKeys.v21621, maskMove84), (EN.Certificate.SharedKeys.v21685, maskMove35), (EN.Certificate.SharedKeys.v22086, maskMove63), (EN.Certificate.SharedKeys.v22123, maskMove36), (EN.Certificate.SharedKeys.v22153, maskMove78), (EN.Certificate.SharedKeys.v22198, maskMove37), (EN.Certificate.SharedKeys.v22718, maskMove64), (EN.Certificate.SharedKeys.v22773, maskMove38), (EN.Certificate.SharedKeys.v22153, maskMove85), (EN.Certificate.SharedKeys.v22198, maskMove39), (EN.Certificate.SharedKeys.v22718, maskMove65), (EN.Certificate.SharedKeys.v22773, maskMove40), (EN.Certificate.SharedKeys.v22892, maskMove79), (EN.Certificate.SharedKeys.v22931, maskMove41), (EN.Certificate.SharedKeys.v23249, maskMove66), (EN.Certificate.SharedKeys.v23297, maskMove42), (EN.Certificate.SharedKeys.v23487, maskMove86), (EN.Certificate.SharedKeys.v23512, maskMove51), (EN.Certificate.SharedKeys.v23617, maskMove71), (EN.Certificate.SharedKeys.v23638, maskMove52), (EN.Certificate.SharedKeys.v23655, maskMove82), (EN.Certificate.SharedKeys.v23678, maskMove53), (EN.Certificate.SharedKeys.v23717, maskMove72), (EN.Certificate.SharedKeys.v23765, maskMove54), (EN.Certificate.SharedKeys.v23655, maskMove87), (EN.Certificate.SharedKeys.v23678, maskMove55), (EN.Certificate.SharedKeys.v23717, maskMove73), (EN.Certificate.SharedKeys.v23765, maskMove56), (EN.Certificate.SharedKeys.v23795, maskMove83), (EN.Certificate.SharedKeys.v23829, maskMove57), (EN.Certificate.SharedKeys.v23863, maskMove74), (EN.Certificate.SharedKeys.v23905, maskMove58)]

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
  replayPatternAt 4 ⟨633, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-441065) 16777216, #[(⟨6, 633, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39459, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39541, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39666, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39667, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39672, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40562, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40565, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40566, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40567, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40572, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04515, maskMove26), (EN.Certificate.SharedKeys.v21632, maskMove88), (EN.Certificate.SharedKeys.v21697, maskMove43), (EN.Certificate.SharedKeys.v22092, maskMove67), (EN.Certificate.SharedKeys.v22129, maskMove44), (EN.Certificate.SharedKeys.v22160, maskMove80), (EN.Certificate.SharedKeys.v22205, maskMove45), (EN.Certificate.SharedKeys.v22726, maskMove68), (EN.Certificate.SharedKeys.v22781, maskMove46), (EN.Certificate.SharedKeys.v22160, maskMove89), (EN.Certificate.SharedKeys.v22205, maskMove47), (EN.Certificate.SharedKeys.v22726, maskMove69), (EN.Certificate.SharedKeys.v22781, maskMove48), (EN.Certificate.SharedKeys.v22898, maskMove81), (EN.Certificate.SharedKeys.v22937, maskMove49), (EN.Certificate.SharedKeys.v23256, maskMove70), (EN.Certificate.SharedKeys.v23304, maskMove50), (EN.Certificate.SharedKeys.v23487, maskMove86), (EN.Certificate.SharedKeys.v23512, maskMove51), (EN.Certificate.SharedKeys.v23617, maskMove71), (EN.Certificate.SharedKeys.v23638, maskMove52), (EN.Certificate.SharedKeys.v23655, maskMove82), (EN.Certificate.SharedKeys.v23678, maskMove53), (EN.Certificate.SharedKeys.v23717, maskMove72), (EN.Certificate.SharedKeys.v23765, maskMove54), (EN.Certificate.SharedKeys.v23655, maskMove87), (EN.Certificate.SharedKeys.v23678, maskMove55), (EN.Certificate.SharedKeys.v23717, maskMove73), (EN.Certificate.SharedKeys.v23765, maskMove56), (EN.Certificate.SharedKeys.v23795, maskMove83), (EN.Certificate.SharedKeys.v23829, maskMove57), (EN.Certificate.SharedKeys.v23863, maskMove74), (EN.Certificate.SharedKeys.v23905, maskMove58)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowMaskMovesOK pattern7 sizeOK7 5 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨633, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-3518695) 67108864, #[(⟨6, 633, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2297, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6645, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6652, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39539, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39541, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39667, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39673, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39923, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40499, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40567, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40573, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04524, maskMove26), (EN.Certificate.SharedKeys.v16145, maskMove27), (EN.Certificate.SharedKeys.v16539, maskMove28), (EN.Certificate.SharedKeys.v16564, maskMove29), (EN.Certificate.SharedKeys.v17802, maskMove30), (EN.Certificate.SharedKeys.v16564, maskMove31), (EN.Certificate.SharedKeys.v17802, maskMove32), (EN.Certificate.SharedKeys.v17858, maskMove33), (EN.Certificate.SharedKeys.v21580, maskMove34), (EN.Certificate.SharedKeys.v21688, maskMove35), (EN.Certificate.SharedKeys.v22124, maskMove36), (EN.Certificate.SharedKeys.v22199, maskMove37), (EN.Certificate.SharedKeys.v22774, maskMove38), (EN.Certificate.SharedKeys.v22199, maskMove39), (EN.Certificate.SharedKeys.v22774, maskMove40), (EN.Certificate.SharedKeys.v22932, maskMove41), (EN.Certificate.SharedKeys.v23298, maskMove42), (EN.Certificate.SharedKeys.v21688, maskMove43), (EN.Certificate.SharedKeys.v22124, maskMove44), (EN.Certificate.SharedKeys.v22199, maskMove45), (EN.Certificate.SharedKeys.v22774, maskMove46), (EN.Certificate.SharedKeys.v22199, maskMove47), (EN.Certificate.SharedKeys.v22774, maskMove48), (EN.Certificate.SharedKeys.v22932, maskMove49), (EN.Certificate.SharedKeys.v23298, maskMove50), (EN.Certificate.SharedKeys.v23513, maskMove51), (EN.Certificate.SharedKeys.v23639, maskMove52), (EN.Certificate.SharedKeys.v23679, maskMove53), (EN.Certificate.SharedKeys.v23766, maskMove54), (EN.Certificate.SharedKeys.v23679, maskMove55), (EN.Certificate.SharedKeys.v23766, maskMove56), (EN.Certificate.SharedKeys.v23830, maskMove57), (EN.Certificate.SharedKeys.v23906, maskMove58)]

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
  replayPatternAt 4 ⟨633, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (347325) 33554432, #[(⟨6, 633, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2545, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 6645, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39409, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39539, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39666, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39667, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 39922, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39923, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40562, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40567, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40574, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04523, maskMove26), (EN.Certificate.SharedKeys.v16404, maskMove59), (EN.Certificate.SharedKeys.v16539, maskMove28), (EN.Certificate.SharedKeys.v17738, maskMove60), (EN.Certificate.SharedKeys.v17802, maskMove30), (EN.Certificate.SharedKeys.v17738, maskMove61), (EN.Certificate.SharedKeys.v17802, maskMove32), (EN.Certificate.SharedKeys.v21563, maskMove62), (EN.Certificate.SharedKeys.v21580, maskMove34), (EN.Certificate.SharedKeys.v22087, maskMove63), (EN.Certificate.SharedKeys.v22124, maskMove36), (EN.Certificate.SharedKeys.v22719, maskMove64), (EN.Certificate.SharedKeys.v22774, maskMove38), (EN.Certificate.SharedKeys.v22719, maskMove65), (EN.Certificate.SharedKeys.v22774, maskMove40), (EN.Certificate.SharedKeys.v23250, maskMove66), (EN.Certificate.SharedKeys.v23298, maskMove42), (EN.Certificate.SharedKeys.v22087, maskMove67), (EN.Certificate.SharedKeys.v22124, maskMove44), (EN.Certificate.SharedKeys.v22719, maskMove68), (EN.Certificate.SharedKeys.v22774, maskMove46), (EN.Certificate.SharedKeys.v22719, maskMove69), (EN.Certificate.SharedKeys.v22774, maskMove48), (EN.Certificate.SharedKeys.v23250, maskMove70), (EN.Certificate.SharedKeys.v23298, maskMove50), (EN.Certificate.SharedKeys.v23618, maskMove71), (EN.Certificate.SharedKeys.v23639, maskMove52), (EN.Certificate.SharedKeys.v23718, maskMove72), (EN.Certificate.SharedKeys.v23766, maskMove54), (EN.Certificate.SharedKeys.v23718, maskMove73), (EN.Certificate.SharedKeys.v23766, maskMove56), (EN.Certificate.SharedKeys.v23864, maskMove74), (EN.Certificate.SharedKeys.v23906, maskMove58)]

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
  replayPatternAt 4 ⟨633, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-1269079) 67108864, #[(⟨6, 633, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2546, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39409, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39541, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39666, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39667, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39672, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39673, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39922, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39923, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40564, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04522, maskMove75), (EN.Certificate.SharedKeys.v16422, maskMove76), (EN.Certificate.SharedKeys.v16564, maskMove29), (EN.Certificate.SharedKeys.v17738, maskMove60), (EN.Certificate.SharedKeys.v17802, maskMove30), (EN.Certificate.SharedKeys.v17773, maskMove77), (EN.Certificate.SharedKeys.v17858, maskMove33), (EN.Certificate.SharedKeys.v21563, maskMove62), (EN.Certificate.SharedKeys.v21580, maskMove34), (EN.Certificate.SharedKeys.v22154, maskMove78), (EN.Certificate.SharedKeys.v22199, maskMove37), (EN.Certificate.SharedKeys.v22719, maskMove64), (EN.Certificate.SharedKeys.v22774, maskMove38), (EN.Certificate.SharedKeys.v22893, maskMove79), (EN.Certificate.SharedKeys.v22932, maskMove41), (EN.Certificate.SharedKeys.v23250, maskMove66), (EN.Certificate.SharedKeys.v23298, maskMove42), (EN.Certificate.SharedKeys.v22154, maskMove80), (EN.Certificate.SharedKeys.v22199, maskMove45), (EN.Certificate.SharedKeys.v22719, maskMove68), (EN.Certificate.SharedKeys.v22774, maskMove46), (EN.Certificate.SharedKeys.v22893, maskMove81), (EN.Certificate.SharedKeys.v22932, maskMove49), (EN.Certificate.SharedKeys.v23250, maskMove70), (EN.Certificate.SharedKeys.v23298, maskMove50), (EN.Certificate.SharedKeys.v23656, maskMove82), (EN.Certificate.SharedKeys.v23679, maskMove53), (EN.Certificate.SharedKeys.v23718, maskMove72), (EN.Certificate.SharedKeys.v23766, maskMove54), (EN.Certificate.SharedKeys.v23796, maskMove83), (EN.Certificate.SharedKeys.v23830, maskMove57), (EN.Certificate.SharedKeys.v23864, maskMove74), (EN.Certificate.SharedKeys.v23906, maskMove58)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowMaskMovesOK pattern10 sizeOK10 2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (-1269079) 67108864, #[(⟨6, 633, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 2546, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2554, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6641, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6645, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6644, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6652, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39409, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39411, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39541, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39666, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39667, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39672, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39673, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39922, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39923, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40564, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40565, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40566, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨633, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (932375) 67108864, #[(⟨6, 633, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39459, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39541, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39666, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39667, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39672, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40562, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40565, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40566, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40567, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40572, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v04521, maskMove90), (EN.Certificate.SharedKeys.v21623, maskMove84), (EN.Certificate.SharedKeys.v21688, maskMove35), (EN.Certificate.SharedKeys.v22087, maskMove63), (EN.Certificate.SharedKeys.v22124, maskMove36), (EN.Certificate.SharedKeys.v22154, maskMove78), (EN.Certificate.SharedKeys.v22199, maskMove37), (EN.Certificate.SharedKeys.v22719, maskMove64), (EN.Certificate.SharedKeys.v22774, maskMove38), (EN.Certificate.SharedKeys.v22154, maskMove85), (EN.Certificate.SharedKeys.v22199, maskMove39), (EN.Certificate.SharedKeys.v22719, maskMove65), (EN.Certificate.SharedKeys.v22774, maskMove40), (EN.Certificate.SharedKeys.v22893, maskMove79), (EN.Certificate.SharedKeys.v22932, maskMove41), (EN.Certificate.SharedKeys.v23250, maskMove66), (EN.Certificate.SharedKeys.v23298, maskMove42), (EN.Certificate.SharedKeys.v23488, maskMove86), (EN.Certificate.SharedKeys.v23513, maskMove51), (EN.Certificate.SharedKeys.v23618, maskMove71), (EN.Certificate.SharedKeys.v23639, maskMove52), (EN.Certificate.SharedKeys.v23656, maskMove82), (EN.Certificate.SharedKeys.v23679, maskMove53), (EN.Certificate.SharedKeys.v23718, maskMove72), (EN.Certificate.SharedKeys.v23766, maskMove54), (EN.Certificate.SharedKeys.v23656, maskMove87), (EN.Certificate.SharedKeys.v23679, maskMove55), (EN.Certificate.SharedKeys.v23718, maskMove73), (EN.Certificate.SharedKeys.v23766, maskMove56), (EN.Certificate.SharedKeys.v23796, maskMove83), (EN.Certificate.SharedKeys.v23830, maskMove57), (EN.Certificate.SharedKeys.v23864, maskMove74), (EN.Certificate.SharedKeys.v23906, maskMove58)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowMaskMovesOK pattern12 sizeOK12 4 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_maskMoves _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (932375) 67108864, #[(⟨6, 633, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 633, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39459, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39475, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39538, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39540, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39541, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39666, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39667, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39672, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39922, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40498, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40499, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40562, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40565, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40566, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40567, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40572, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40573, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40574, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨185, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-1325385) 16777216, #[(⟨5, 185, 3, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 3, 4, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 633, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 762, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1788, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5907, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5941, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5941, 4, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 4, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 8, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01937, maskMove17), (EN.Certificate.SharedKeys.v04531, maskMove26), (EN.Certificate.SharedKeys.v06149, maskMove91), (EN.Certificate.SharedKeys.v06311, maskMove2), (EN.Certificate.SharedKeys.v08774, maskMove4), (EN.Certificate.SharedKeys.v06332, maskMove92), (EN.Certificate.SharedKeys.v08788, maskMove93), (EN.Certificate.SharedKeys.v09141, maskMove6), (EN.Certificate.SharedKeys.v12078, maskMove8), (EN.Certificate.SharedKeys.v12312, maskMove94), (EN.Certificate.SharedKeys.v12369, maskMove21), (EN.Certificate.SharedKeys.v12542, maskMove95), (EN.Certificate.SharedKeys.v12642, maskMove96), (EN.Certificate.SharedKeys.v12584, maskMove97), (EN.Certificate.SharedKeys.v12731, maskMove98), (EN.Certificate.SharedKeys.v12996, maskMove14), (EN.Certificate.SharedKeys.v13355, maskMove16)]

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
  replayPatternAt 3 ⟨185, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-2714211) 67108864, #[(⟨5, 185, 3, 4, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 185, 3, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 663, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 761, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 923, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1781, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5873, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5875, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 926, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5911, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1885, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 0, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1885, 4, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5943, 4, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5950, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 8, 9, #[0, 1, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v01936, maskMove17), (EN.Certificate.SharedKeys.v04807, maskMove99), (EN.Certificate.SharedKeys.v06149, maskMove91), (EN.Certificate.SharedKeys.v07126, maskMove3), (EN.Certificate.SharedKeys.v08774, maskMove4), (EN.Certificate.SharedKeys.v07186, maskMove100), (EN.Certificate.SharedKeys.v08788, maskMove93), (EN.Certificate.SharedKeys.v11975, maskMove7), (EN.Certificate.SharedKeys.v12078, maskMove8), (EN.Certificate.SharedKeys.v07235, maskMove20), (EN.Certificate.SharedKeys.v12369, maskMove21), (EN.Certificate.SharedKeys.v09850, maskMove11), (EN.Certificate.SharedKeys.v12642, maskMove96), (EN.Certificate.SharedKeys.v09976, maskMove24), (EN.Certificate.SharedKeys.v12731, maskMove98), (EN.Certificate.SharedKeys.v13083, maskMove15), (EN.Certificate.SharedKeys.v13355, maskMove16)]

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

end EN.Certificate.ReplayDegreeRows.Rows03376
end
