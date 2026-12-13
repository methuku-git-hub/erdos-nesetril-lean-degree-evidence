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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P006
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P015
public import ENReplay.Keys.P017
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P027
public import ENReplay.Keys.P028
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P037
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P040
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import ENReplay.Keys.P043
public import ENReplay.Keys.P044
public import ENReplay.Keys.P045
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P048
public import ENReplay.Keys.P049
public import ENReplay.Keys.P051
public import ENReplay.Keys.P052
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P055
public import ENReplay.Keys.P056

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows07360

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 3
  source := 223
  destination := 223
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 4
  source := 703
  destination := 703
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 959
  destination := 959
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 4
  source := 2751
  destination := 959
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 4
  source := 3007
  destination := 1919
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 4
  source := 8895
  destination := 1887
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 9151
  destination := 2015
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 4
  source := 10943
  destination := 5951
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 4
  source := 11199
  destination := 6015
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 4
  source := 17087
  destination := 1887
  witness := ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 17343
  destination := 5951
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 19135
  destination := 2015
  witness := ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 19391
  destination := 6015
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 4
  source := 25279
  destination := 7071
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 25535
  destination := 7103
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 4
  source := 27327
  destination := 7103
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 27583
  destination := 7167
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 3
  source := 223
  destination := 223
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 943
  destination := 763
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 2991
  destination := 1915
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 9135
  destination := 1917
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 11183
  destination := 6011
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 17327
  destination := 5943
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 19375
  destination := 6011
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 25519
  destination := 7101
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 27567
  destination := 7166
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 17071
  destination := 1781
  witness := ⟨#[1, 3, 2, 4, 0, 5], #[4, 0, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 19119
  destination := 1917
  witness := ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 25263
  destination := 6010
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 27311
  destination := 7101
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 8879
  destination := 1781
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 4
  source := 10927
  destination := 5943
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 4
  source := 763
  destination := 763
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 2555
  destination := 2555
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 3579
  destination := 3067
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 18939
  destination := 6907
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 19963
  destination := 7159
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 133627
  destination := 6909
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 134651
  destination := 7165
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 150011
  destination := 39675
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 151035
  destination := 39927
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 526843
  destination := 39543
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 527867
  destination := 41967
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 543227
  destination := 43887
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 544251
  destination := 44015
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 657915
  destination := 43901
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 658939
  destination := 44027
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 674299
  destination := 48055
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 675323
  destination := 48119
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1051131
  destination := 42423
  witness := ⟨#[0, 1, 3, 4, 6, 2, 5], #[0, 1, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1052155
  destination := 42487
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1067515
  destination := 44471
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1068539
  destination := 44535
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1182203
  destination := 44475
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1183227
  destination := 44539
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1198587
  destination := 48567
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1199611
  destination := 48631
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1575419
  destination := 48695
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1576443
  destination := 48759
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1591803
  destination := 48823
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1592827
  destination := 48887
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1706491
  destination := 48827
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1707515
  destination := 48891
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1722875
  destination := 48893
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 1723899
  destination := 48895
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 3547
  destination := 2927
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 19931
  destination := 7155
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 134619
  destination := 7157
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 151003
  destination := 39923
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 527835
  destination := 41959
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 544219
  destination := 44011
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 658907
  destination := 44025
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 675291
  destination := 48117
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1052123
  destination := 42235
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1068507
  destination := 44407
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1183195
  destination := 44537
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1199579
  destination := 48629
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1576411
  destination := 48758
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1592795
  destination := 48886
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1707483
  destination := 48890
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1723867
  destination := 48894
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 18907
  destination := 6891
  witness := ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 149979
  destination := 39667
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 543195
  destination := 43879
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 674267
  destination := 48053
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1067483
  destination := 44403
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 1198555
  destination := 48565
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1591771
  destination := 48822
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1722843
  destination := 48892
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 133595
  destination := 6894
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 657883
  destination := 43894
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 1182171
  destination := 44473
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 1706459
  destination := 48826
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 526811
  destination := 39527
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 1575387
  destination := 48694
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 1051099
  destination := 42221
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 8895
  destination := 1887
  witness := ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 17087
  destination := 1887
  witness := ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 25279
  destination := 7071
  witness := ⟨#[0, 2, 5, 1, 3, 4], #[0, 3, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 4
  source := 27327
  destination := 7103
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 4
  source := 2735
  destination := 763
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-128989) 8388608, #[(⟨5, 223, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 223, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02817, maskMove0), (EN.Certificate.SharedKeys.v05696, maskMove1), (EN.Certificate.SharedKeys.v07876, maskMove2), (EN.Certificate.SharedKeys.v07877, maskMove3), (EN.Certificate.SharedKeys.v10736, maskMove4), (EN.Certificate.SharedKeys.v10066, maskMove5), (EN.Certificate.SharedKeys.v11271, maskMove6), (EN.Certificate.SharedKeys.v13148, maskMove7), (EN.Certificate.SharedKeys.v14061, maskMove8), (EN.Certificate.SharedKeys.v10068, maskMove9), (EN.Certificate.SharedKeys.v13149, maskMove10), (EN.Certificate.SharedKeys.v11273, maskMove11), (EN.Certificate.SharedKeys.v14062, maskMove12), (EN.Certificate.SharedKeys.v14612, maskMove13), (EN.Certificate.SharedKeys.v14901, maskMove14), (EN.Certificate.SharedKeys.v14904, maskMove15), (EN.Certificate.SharedKeys.v15297, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-100531) 33554432, #[(⟨5, 223, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 223, 0, 1, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 763, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02814, maskMove17), (EN.Certificate.SharedKeys.v06435, maskMove18), (EN.Certificate.SharedKeys.v07876, maskMove2), (EN.Certificate.SharedKeys.v10224, maskMove19), (EN.Certificate.SharedKeys.v10736, maskMove4), (EN.Certificate.SharedKeys.v10449, maskMove20), (EN.Certificate.SharedKeys.v11271, maskMove6), (EN.Certificate.SharedKeys.v13632, maskMove21), (EN.Certificate.SharedKeys.v14061, maskMove8), (EN.Certificate.SharedKeys.v12598, maskMove22), (EN.Certificate.SharedKeys.v13149, maskMove10), (EN.Certificate.SharedKeys.v13633, maskMove23), (EN.Certificate.SharedKeys.v14062, maskMove12), (EN.Certificate.SharedKeys.v14697, maskMove24), (EN.Certificate.SharedKeys.v14901, maskMove14), (EN.Certificate.SharedKeys.v15135, maskMove25), (EN.Certificate.SharedKeys.v15297, maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-24785) 4194304, #[(⟨5, 223, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 223, 0, 1, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1781, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02811, maskMove0), (EN.Certificate.SharedKeys.v08814, maskMove26), (EN.Certificate.SharedKeys.v10068, maskMove9), (EN.Certificate.SharedKeys.v12598, maskMove22), (EN.Certificate.SharedKeys.v13149, maskMove10), (EN.Certificate.SharedKeys.v10452, maskMove27), (EN.Certificate.SharedKeys.v11273, maskMove11), (EN.Certificate.SharedKeys.v13633, maskMove23), (EN.Certificate.SharedKeys.v14062, maskMove12), (EN.Certificate.SharedKeys.v13608, maskMove28), (EN.Certificate.SharedKeys.v14612, maskMove13), (EN.Certificate.SharedKeys.v14697, maskMove24), (EN.Certificate.SharedKeys.v14901, maskMove14), (EN.Certificate.SharedKeys.v14700, maskMove29), (EN.Certificate.SharedKeys.v14904, maskMove15), (EN.Certificate.SharedKeys.v15135, maskMove25), (EN.Certificate.SharedKeys.v15297, maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-49525) 16777216, #[(⟨5, 223, 0, 1, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 223, 0, 1, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 1781, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02812, maskMove0), (EN.Certificate.SharedKeys.v08813, maskMove30), (EN.Certificate.SharedKeys.v10066, maskMove5), (EN.Certificate.SharedKeys.v10449, maskMove20), (EN.Certificate.SharedKeys.v11271, maskMove6), (EN.Certificate.SharedKeys.v12597, maskMove31), (EN.Certificate.SharedKeys.v13148, maskMove7), (EN.Certificate.SharedKeys.v13632, maskMove21), (EN.Certificate.SharedKeys.v14061, maskMove8), (EN.Certificate.SharedKeys.v13608, maskMove28), (EN.Certificate.SharedKeys.v14612, maskMove13), (EN.Certificate.SharedKeys.v14697, maskMove24), (EN.Certificate.SharedKeys.v14901, maskMove14), (EN.Certificate.SharedKeys.v14700, maskMove29), (EN.Certificate.SharedKeys.v14904, maskMove15), (EN.Certificate.SharedKeys.v15135, maskMove25), (EN.Certificate.SharedKeys.v15297, maskMove16)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-173663) 33554432, #[(⟨6, 763, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06437, maskMove32), (EN.Certificate.SharedKeys.v16583, maskMove33), (EN.Certificate.SharedKeys.v17356, maskMove34), (EN.Certificate.SharedKeys.v18683, maskMove35), (EN.Certificate.SharedKeys.v19665, maskMove36), (EN.Certificate.SharedKeys.v18742, maskMove37), (EN.Certificate.SharedKeys.v19765, maskMove38), (EN.Certificate.SharedKeys.v23015, maskMove39), (EN.Certificate.SharedKeys.v23374, maskMove40), (EN.Certificate.SharedKeys.v22287, maskMove41), (EN.Certificate.SharedKeys.v24368, maskMove42), (EN.Certificate.SharedKeys.v25925, maskMove43), (EN.Certificate.SharedKeys.v26910, maskMove44), (EN.Certificate.SharedKeys.v26323, maskMove45), (EN.Certificate.SharedKeys.v27125, maskMove46), (EN.Certificate.SharedKeys.v30590, maskMove47), (EN.Certificate.SharedKeys.v31101, maskMove48), (EN.Certificate.SharedKeys.v25196, maskMove49), (EN.Certificate.SharedKeys.v25393, maskMove50), (EN.Certificate.SharedKeys.v28372, maskMove51), (EN.Certificate.SharedKeys.v29040, maskMove52), (EN.Certificate.SharedKeys.v28594, maskMove53), (EN.Certificate.SharedKeys.v29276, maskMove54), (EN.Certificate.SharedKeys.v31478, maskMove55), (EN.Certificate.SharedKeys.v31853, maskMove56), (EN.Certificate.SharedKeys.v32282, maskMove57), (EN.Certificate.SharedKeys.v32793, maskMove58), (EN.Certificate.SharedKeys.v33246, maskMove59), (EN.Certificate.SharedKeys.v33894, maskMove60), (EN.Certificate.SharedKeys.v33460, maskMove61), (EN.Certificate.SharedKeys.v33992, maskMove62), (EN.Certificate.SharedKeys.v34163, maskMove63), (EN.Certificate.SharedKeys.v34359, maskMove64)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-1327711) 67108864, #[(⟨6, 763, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06436, maskMove32), (EN.Certificate.SharedKeys.v16970, maskMove65), (EN.Certificate.SharedKeys.v17356, maskMove34), (EN.Certificate.SharedKeys.v19470, maskMove66), (EN.Certificate.SharedKeys.v19665, maskMove36), (EN.Certificate.SharedKeys.v19555, maskMove67), (EN.Certificate.SharedKeys.v19765, maskMove38), (EN.Certificate.SharedKeys.v23284, maskMove68), (EN.Certificate.SharedKeys.v23374, maskMove40), (EN.Certificate.SharedKeys.v24240, maskMove69), (EN.Certificate.SharedKeys.v24368, maskMove42), (EN.Certificate.SharedKeys.v26656, maskMove70), (EN.Certificate.SharedKeys.v26910, maskMove44), (EN.Certificate.SharedKeys.v27018, maskMove71), (EN.Certificate.SharedKeys.v27125, maskMove46), (EN.Certificate.SharedKeys.v31022, maskMove72), (EN.Certificate.SharedKeys.v31101, maskMove48), (EN.Certificate.SharedKeys.v24932, maskMove73), (EN.Certificate.SharedKeys.v25393, maskMove50), (EN.Certificate.SharedKeys.v27869, maskMove74), (EN.Certificate.SharedKeys.v29040, maskMove52), (EN.Certificate.SharedKeys.v29143, maskMove75), (EN.Certificate.SharedKeys.v29276, maskMove54), (EN.Certificate.SharedKeys.v31774, maskMove76), (EN.Certificate.SharedKeys.v31853, maskMove56), (EN.Certificate.SharedKeys.v32715, maskMove77), (EN.Certificate.SharedKeys.v32793, maskMove58), (EN.Certificate.SharedKeys.v33839, maskMove78), (EN.Certificate.SharedKeys.v33894, maskMove60), (EN.Certificate.SharedKeys.v33941, maskMove79), (EN.Certificate.SharedKeys.v33992, maskMove62), (EN.Certificate.SharedKeys.v34254, maskMove80), (EN.Certificate.SharedKeys.v34359, maskMove64)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (23079) 33554432, #[(⟨6, 763, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6891, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06435, maskMove32), (EN.Certificate.SharedKeys.v18414, maskMove81), (EN.Certificate.SharedKeys.v18683, maskMove35), (EN.Certificate.SharedKeys.v19470, maskMove66), (EN.Certificate.SharedKeys.v19665, maskMove36), (EN.Certificate.SharedKeys.v22758, maskMove82), (EN.Certificate.SharedKeys.v23015, maskMove39), (EN.Certificate.SharedKeys.v23284, maskMove68), (EN.Certificate.SharedKeys.v23374, maskMove40), (EN.Certificate.SharedKeys.v25796, maskMove83), (EN.Certificate.SharedKeys.v25925, maskMove43), (EN.Certificate.SharedKeys.v26656, maskMove70), (EN.Certificate.SharedKeys.v26910, maskMove44), (EN.Certificate.SharedKeys.v30523, maskMove84), (EN.Certificate.SharedKeys.v30590, maskMove47), (EN.Certificate.SharedKeys.v31022, maskMove72), (EN.Certificate.SharedKeys.v31101, maskMove48), (EN.Certificate.SharedKeys.v27727, maskMove85), (EN.Certificate.SharedKeys.v28372, maskMove51), (EN.Certificate.SharedKeys.v27869, maskMove74), (EN.Certificate.SharedKeys.v29040, maskMove52), (EN.Certificate.SharedKeys.v31411, maskMove86), (EN.Certificate.SharedKeys.v31478, maskMove55), (EN.Certificate.SharedKeys.v31774, maskMove76), (EN.Certificate.SharedKeys.v31853, maskMove56), (EN.Certificate.SharedKeys.v33168, maskMove87), (EN.Certificate.SharedKeys.v33246, maskMove59), (EN.Certificate.SharedKeys.v33839, maskMove78), (EN.Certificate.SharedKeys.v33894, maskMove60), (EN.Certificate.SharedKeys.v34072, maskMove88), (EN.Certificate.SharedKeys.v34163, maskMove63), (EN.Certificate.SharedKeys.v34254, maskMove80), (EN.Certificate.SharedKeys.v34359, maskMove64)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-56881) 33554432, #[(⟨6, 763, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 0, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6894, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06434, maskMove32), (EN.Certificate.SharedKeys.v18519, maskMove89), (EN.Certificate.SharedKeys.v18742, maskMove37), (EN.Certificate.SharedKeys.v19555, maskMove67), (EN.Certificate.SharedKeys.v19765, maskMove38), (EN.Certificate.SharedKeys.v22758, maskMove82), (EN.Certificate.SharedKeys.v23015, maskMove39), (EN.Certificate.SharedKeys.v23284, maskMove68), (EN.Certificate.SharedKeys.v23374, maskMove40), (EN.Certificate.SharedKeys.v26169, maskMove90), (EN.Certificate.SharedKeys.v26323, maskMove45), (EN.Certificate.SharedKeys.v27018, maskMove71), (EN.Certificate.SharedKeys.v27125, maskMove46), (EN.Certificate.SharedKeys.v30523, maskMove84), (EN.Certificate.SharedKeys.v30590, maskMove47), (EN.Certificate.SharedKeys.v31022, maskMove72), (EN.Certificate.SharedKeys.v31101, maskMove48), (EN.Certificate.SharedKeys.v28483, maskMove91), (EN.Certificate.SharedKeys.v28594, maskMove53), (EN.Certificate.SharedKeys.v29143, maskMove75), (EN.Certificate.SharedKeys.v29276, maskMove54), (EN.Certificate.SharedKeys.v31411, maskMove86), (EN.Certificate.SharedKeys.v31478, maskMove55), (EN.Certificate.SharedKeys.v31774, maskMove76), (EN.Certificate.SharedKeys.v31853, maskMove56), (EN.Certificate.SharedKeys.v33382, maskMove92), (EN.Certificate.SharedKeys.v33460, maskMove61), (EN.Certificate.SharedKeys.v33941, maskMove79), (EN.Certificate.SharedKeys.v33992, maskMove62), (EN.Certificate.SharedKeys.v34072, maskMove88), (EN.Certificate.SharedKeys.v34163, maskMove63), (EN.Certificate.SharedKeys.v34254, maskMove80), (EN.Certificate.SharedKeys.v34359, maskMove64)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-560107) 67108864, #[(⟨6, 763, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 0, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39527, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06433, maskMove32), (EN.Certificate.SharedKeys.v21872, maskMove93), (EN.Certificate.SharedKeys.v22287, maskMove41), (EN.Certificate.SharedKeys.v24240, maskMove69), (EN.Certificate.SharedKeys.v24368, maskMove42), (EN.Certificate.SharedKeys.v25796, maskMove83), (EN.Certificate.SharedKeys.v25925, maskMove43), (EN.Certificate.SharedKeys.v26656, maskMove70), (EN.Certificate.SharedKeys.v26910, maskMove44), (EN.Certificate.SharedKeys.v26169, maskMove90), (EN.Certificate.SharedKeys.v26323, maskMove45), (EN.Certificate.SharedKeys.v27018, maskMove71), (EN.Certificate.SharedKeys.v27125, maskMove46), (EN.Certificate.SharedKeys.v30523, maskMove84), (EN.Certificate.SharedKeys.v30590, maskMove47), (EN.Certificate.SharedKeys.v31022, maskMove72), (EN.Certificate.SharedKeys.v31101, maskMove48), (EN.Certificate.SharedKeys.v32216, maskMove94), (EN.Certificate.SharedKeys.v32282, maskMove57), (EN.Certificate.SharedKeys.v32715, maskMove77), (EN.Certificate.SharedKeys.v32793, maskMove58), (EN.Certificate.SharedKeys.v33168, maskMove87), (EN.Certificate.SharedKeys.v33246, maskMove59), (EN.Certificate.SharedKeys.v33839, maskMove78), (EN.Certificate.SharedKeys.v33894, maskMove60), (EN.Certificate.SharedKeys.v33382, maskMove92), (EN.Certificate.SharedKeys.v33460, maskMove61), (EN.Certificate.SharedKeys.v33941, maskMove79), (EN.Certificate.SharedKeys.v33992, maskMove62), (EN.Certificate.SharedKeys.v34072, maskMove88), (EN.Certificate.SharedKeys.v34163, maskMove63), (EN.Certificate.SharedKeys.v34254, maskMove80), (EN.Certificate.SharedKeys.v34359, maskMove64)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-72235) 4194304, #[(⟨6, 763, 0, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42221, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06432, maskMove32), (EN.Certificate.SharedKeys.v24712, maskMove95), (EN.Certificate.SharedKeys.v25196, maskMove49), (EN.Certificate.SharedKeys.v24932, maskMove73), (EN.Certificate.SharedKeys.v25393, maskMove50), (EN.Certificate.SharedKeys.v27727, maskMove85), (EN.Certificate.SharedKeys.v28372, maskMove51), (EN.Certificate.SharedKeys.v27869, maskMove74), (EN.Certificate.SharedKeys.v29040, maskMove52), (EN.Certificate.SharedKeys.v28483, maskMove91), (EN.Certificate.SharedKeys.v28594, maskMove53), (EN.Certificate.SharedKeys.v29143, maskMove75), (EN.Certificate.SharedKeys.v29276, maskMove54), (EN.Certificate.SharedKeys.v31411, maskMove86), (EN.Certificate.SharedKeys.v31478, maskMove55), (EN.Certificate.SharedKeys.v31774, maskMove76), (EN.Certificate.SharedKeys.v31853, maskMove56), (EN.Certificate.SharedKeys.v32216, maskMove94), (EN.Certificate.SharedKeys.v32282, maskMove57), (EN.Certificate.SharedKeys.v32715, maskMove77), (EN.Certificate.SharedKeys.v32793, maskMove58), (EN.Certificate.SharedKeys.v33168, maskMove87), (EN.Certificate.SharedKeys.v33246, maskMove59), (EN.Certificate.SharedKeys.v33839, maskMove78), (EN.Certificate.SharedKeys.v33894, maskMove60), (EN.Certificate.SharedKeys.v33382, maskMove92), (EN.Certificate.SharedKeys.v33460, maskMove61), (EN.Certificate.SharedKeys.v33941, maskMove79), (EN.Certificate.SharedKeys.v33992, maskMove62), (EN.Certificate.SharedKeys.v34072, maskMove88), (EN.Certificate.SharedKeys.v34163, maskMove63), (EN.Certificate.SharedKeys.v34254, maskMove80), (EN.Certificate.SharedKeys.v34359, maskMove64)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-20773) 2097152, #[(⟨5, 223, 0, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 2, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02833, maskMove0), (EN.Certificate.SharedKeys.v06444, maskMove18), (EN.Certificate.SharedKeys.v07883, maskMove2), (EN.Certificate.SharedKeys.v10231, maskMove19), (EN.Certificate.SharedKeys.v10750, maskMove4), (EN.Certificate.SharedKeys.v10445, maskMove20), (EN.Certificate.SharedKeys.v11266, maskMove6), (EN.Certificate.SharedKeys.v13640, maskMove21), (EN.Certificate.SharedKeys.v14068, maskMove8), (EN.Certificate.SharedKeys.v12661, maskMove22), (EN.Certificate.SharedKeys.v13205, maskMove10), (EN.Certificate.SharedKeys.v13679, maskMove23), (EN.Certificate.SharedKeys.v14126, maskMove12), (EN.Certificate.SharedKeys.v14693, maskMove24), (EN.Certificate.SharedKeys.v14897, maskMove14), (EN.Certificate.SharedKeys.v15142, maskMove25), (EN.Certificate.SharedKeys.v15304, maskMove16)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-123283) 33554432, #[(⟨5, 223, 0, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 2, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02838, maskMove0), (EN.Certificate.SharedKeys.v05703, maskMove1), (EN.Certificate.SharedKeys.v07883, maskMove2), (EN.Certificate.SharedKeys.v07927, maskMove3), (EN.Certificate.SharedKeys.v10750, maskMove4), (EN.Certificate.SharedKeys.v10061, maskMove96), (EN.Certificate.SharedKeys.v11266, maskMove6), (EN.Certificate.SharedKeys.v13156, maskMove7), (EN.Certificate.SharedKeys.v14068, maskMove8), (EN.Certificate.SharedKeys.v10120, maskMove97), (EN.Certificate.SharedKeys.v13205, maskMove10), (EN.Certificate.SharedKeys.v11356, maskMove11), (EN.Certificate.SharedKeys.v14126, maskMove12), (EN.Certificate.SharedKeys.v14608, maskMove98), (EN.Certificate.SharedKeys.v14897, maskMove14), (EN.Certificate.SharedKeys.v14970, maskMove99), (EN.Certificate.SharedKeys.v15304, maskMove16)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-36003) 33554432, #[(⟨5, 223, 0, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 2, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 763, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02832, maskMove0), (EN.Certificate.SharedKeys.v06603, maskMove100), (EN.Certificate.SharedKeys.v07927, maskMove3), (EN.Certificate.SharedKeys.v10231, maskMove19), (EN.Certificate.SharedKeys.v10750, maskMove4), (EN.Certificate.SharedKeys.v12605, maskMove31), (EN.Certificate.SharedKeys.v13156, maskMove7), (EN.Certificate.SharedKeys.v13640, maskMove21), (EN.Certificate.SharedKeys.v14068, maskMove8), (EN.Certificate.SharedKeys.v10666, maskMove27), (EN.Certificate.SharedKeys.v11356, maskMove11), (EN.Certificate.SharedKeys.v13679, maskMove23), (EN.Certificate.SharedKeys.v14126, maskMove12), (EN.Certificate.SharedKeys.v14789, maskMove29), (EN.Certificate.SharedKeys.v14970, maskMove99), (EN.Certificate.SharedKeys.v15142, maskMove25), (EN.Certificate.SharedKeys.v15304, maskMove16)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-876791) 67108864, #[(⟨5, 223, 0, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 2, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 1781, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02831, maskMove0), (EN.Certificate.SharedKeys.v08681, maskMove30), (EN.Certificate.SharedKeys.v10061, maskMove96), (EN.Certificate.SharedKeys.v10445, maskMove20), (EN.Certificate.SharedKeys.v11266, maskMove6), (EN.Certificate.SharedKeys.v12605, maskMove31), (EN.Certificate.SharedKeys.v13156, maskMove7), (EN.Certificate.SharedKeys.v13640, maskMove21), (EN.Certificate.SharedKeys.v14068, maskMove8), (EN.Certificate.SharedKeys.v13501, maskMove28), (EN.Certificate.SharedKeys.v14608, maskMove98), (EN.Certificate.SharedKeys.v14693, maskMove24), (EN.Certificate.SharedKeys.v14897, maskMove14), (EN.Certificate.SharedKeys.v14789, maskMove29), (EN.Certificate.SharedKeys.v14970, maskMove99), (EN.Certificate.SharedKeys.v15142, maskMove25), (EN.Certificate.SharedKeys.v15304, maskMove16)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (0, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-435503) 33554432, #[(⟨5, 223, 0, 2, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 2, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 1781, 6, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02830, maskMove0), (EN.Certificate.SharedKeys.v08848, maskMove26), (EN.Certificate.SharedKeys.v10120, maskMove97), (EN.Certificate.SharedKeys.v12661, maskMove22), (EN.Certificate.SharedKeys.v13205, maskMove10), (EN.Certificate.SharedKeys.v10666, maskMove27), (EN.Certificate.SharedKeys.v11356, maskMove11), (EN.Certificate.SharedKeys.v13679, maskMove23), (EN.Certificate.SharedKeys.v14126, maskMove12), (EN.Certificate.SharedKeys.v13501, maskMove28), (EN.Certificate.SharedKeys.v14608, maskMove98), (EN.Certificate.SharedKeys.v14693, maskMove24), (EN.Certificate.SharedKeys.v14897, maskMove14), (EN.Certificate.SharedKeys.v14789, maskMove29), (EN.Certificate.SharedKeys.v14970, maskMove99), (EN.Certificate.SharedKeys.v15142, maskMove25), (EN.Certificate.SharedKeys.v15304, maskMove16)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-40915) 33554432, #[(⟨6, 763, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 0, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06444, maskMove32), (EN.Certificate.SharedKeys.v16584, maskMove33), (EN.Certificate.SharedKeys.v17357, maskMove34), (EN.Certificate.SharedKeys.v18684, maskMove35), (EN.Certificate.SharedKeys.v19667, maskMove36), (EN.Certificate.SharedKeys.v18741, maskMove37), (EN.Certificate.SharedKeys.v19764, maskMove38), (EN.Certificate.SharedKeys.v23016, maskMove39), (EN.Certificate.SharedKeys.v23375, maskMove40), (EN.Certificate.SharedKeys.v22288, maskMove41), (EN.Certificate.SharedKeys.v24370, maskMove42), (EN.Certificate.SharedKeys.v25927, maskMove43), (EN.Certificate.SharedKeys.v26913, maskMove44), (EN.Certificate.SharedKeys.v26321, maskMove45), (EN.Certificate.SharedKeys.v27124, maskMove46), (EN.Certificate.SharedKeys.v30591, maskMove47), (EN.Certificate.SharedKeys.v31102, maskMove48), (EN.Certificate.SharedKeys.v25197, maskMove49), (EN.Certificate.SharedKeys.v25395, maskMove50), (EN.Certificate.SharedKeys.v28373, maskMove51), (EN.Certificate.SharedKeys.v29042, maskMove52), (EN.Certificate.SharedKeys.v28593, maskMove53), (EN.Certificate.SharedKeys.v29275, maskMove54), (EN.Certificate.SharedKeys.v31479, maskMove55), (EN.Certificate.SharedKeys.v31854, maskMove56), (EN.Certificate.SharedKeys.v32283, maskMove57), (EN.Certificate.SharedKeys.v32794, maskMove58), (EN.Certificate.SharedKeys.v33247, maskMove59), (EN.Certificate.SharedKeys.v33895, maskMove60), (EN.Certificate.SharedKeys.v33459, maskMove61), (EN.Certificate.SharedKeys.v33991, maskMove62), (EN.Certificate.SharedKeys.v34164, maskMove63), (EN.Certificate.SharedKeys.v34360, maskMove64)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07360
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07376

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 4
  source := 763
  destination := 763
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 5
  source := 3547
  destination := 2927
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 3579
  destination := 3067
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 19931
  destination := 7155
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 19963
  destination := 7159
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 134619
  destination := 7157
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 134651
  destination := 7165
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 151003
  destination := 39923
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 151035
  destination := 39927
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 527835
  destination := 41959
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 527867
  destination := 41967
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 544219
  destination := 44011
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 544251
  destination := 44015
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 658907
  destination := 44025
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 658939
  destination := 44027
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 675291
  destination := 48117
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 675323
  destination := 48119
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1052123
  destination := 42235
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1052155
  destination := 42487
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1068507
  destination := 44407
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1068539
  destination := 44535
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1183195
  destination := 44537
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1183227
  destination := 44539
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1199579
  destination := 48629
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1199611
  destination := 48631
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1576411
  destination := 48758
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1576443
  destination := 48759
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1592795
  destination := 48886
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1592827
  destination := 48887
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1707483
  destination := 48890
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1707515
  destination := 48891
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1723867
  destination := 48894
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1723899
  destination := 48895
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 18907
  destination := 6891
  witness := ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 18939
  destination := 6907
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 149979
  destination := 39667
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 150011
  destination := 39675
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 543195
  destination := 43879
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 543227
  destination := 43887
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 674267
  destination := 48053
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 674299
  destination := 48055
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1067483
  destination := 44403
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1067515
  destination := 44471
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1198555
  destination := 48565
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1198587
  destination := 48567
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1591771
  destination := 48822
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1591803
  destination := 48823
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1722843
  destination := 48892
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1722875
  destination := 48893
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 133595
  destination := 6894
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 133627
  destination := 6909
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 657883
  destination := 43894
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 657915
  destination := 43901
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1182171
  destination := 44473
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1182203
  destination := 44475
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1706459
  destination := 48826
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1706491
  destination := 48827
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 526811
  destination := 39527
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 526843
  destination := 39543
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1575387
  destination := 48694
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1575419
  destination := 48695
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1051099
  destination := 42221
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1051131
  destination := 42423
  witness := ⟨#[0, 1, 3, 4, 6, 2, 5], #[0, 1, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 3
  source := 223
  destination := 223
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 943
  destination := 763
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 959
  destination := 959
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 2991
  destination := 1915
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 3007
  destination := 1919
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 9135
  destination := 1917
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 9151
  destination := 2015
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 11183
  destination := 6011
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 11199
  destination := 6015
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 17327
  destination := 5943
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 17343
  destination := 5951
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 19375
  destination := 6011
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 19391
  destination := 6015
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 25519
  destination := 7101
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 25535
  destination := 7103
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 27567
  destination := 7166
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 27583
  destination := 7167
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 703
  destination := 703
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 2751
  destination := 959
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 8895
  destination := 1887
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 10943
  destination := 5951
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 17087
  destination := 1887
  witness := ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 19135
  destination := 2015
  witness := ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 25279
  destination := 7071
  witness := ⟨#[0, 4, 3, 2, 1, 5], #[0, 4, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 27327
  destination := 7103
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 2735
  destination := 763
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 10927
  destination := 5943
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 19119
  destination := 1917
  witness := ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 27311
  destination := 7101
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 8879
  destination := 1781
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 25263
  destination := 6010
  witness := ⟨#[2, 4, 3, 1, 0, 5], #[4, 3, 0, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 17071
  destination := 1781
  witness := ⟨#[1, 3, 2, 4, 0, 5], #[4, 0, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 2555
  destination := 2555
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-545201) 67108864, #[(⟨6, 763, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 0, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06443, maskMove0), (EN.Certificate.SharedKeys.v16971, maskMove1), (EN.Certificate.SharedKeys.v17357, maskMove2), (EN.Certificate.SharedKeys.v19471, maskMove3), (EN.Certificate.SharedKeys.v19667, maskMove4), (EN.Certificate.SharedKeys.v19554, maskMove5), (EN.Certificate.SharedKeys.v19764, maskMove6), (EN.Certificate.SharedKeys.v23285, maskMove7), (EN.Certificate.SharedKeys.v23375, maskMove8), (EN.Certificate.SharedKeys.v24241, maskMove9), (EN.Certificate.SharedKeys.v24370, maskMove10), (EN.Certificate.SharedKeys.v26659, maskMove11), (EN.Certificate.SharedKeys.v26913, maskMove12), (EN.Certificate.SharedKeys.v27017, maskMove13), (EN.Certificate.SharedKeys.v27124, maskMove14), (EN.Certificate.SharedKeys.v31023, maskMove15), (EN.Certificate.SharedKeys.v31102, maskMove16), (EN.Certificate.SharedKeys.v24934, maskMove17), (EN.Certificate.SharedKeys.v25395, maskMove18), (EN.Certificate.SharedKeys.v27871, maskMove19), (EN.Certificate.SharedKeys.v29042, maskMove20), (EN.Certificate.SharedKeys.v29142, maskMove21), (EN.Certificate.SharedKeys.v29275, maskMove22), (EN.Certificate.SharedKeys.v31775, maskMove23), (EN.Certificate.SharedKeys.v31854, maskMove24), (EN.Certificate.SharedKeys.v32716, maskMove25), (EN.Certificate.SharedKeys.v32794, maskMove26), (EN.Certificate.SharedKeys.v33840, maskMove27), (EN.Certificate.SharedKeys.v33895, maskMove28), (EN.Certificate.SharedKeys.v33940, maskMove29), (EN.Certificate.SharedKeys.v33991, maskMove30), (EN.Certificate.SharedKeys.v34255, maskMove31), (EN.Certificate.SharedKeys.v34360, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-382501) 67108864, #[(⟨6, 763, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 0, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6891, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06442, maskMove0), (EN.Certificate.SharedKeys.v18417, maskMove33), (EN.Certificate.SharedKeys.v18684, maskMove34), (EN.Certificate.SharedKeys.v19471, maskMove3), (EN.Certificate.SharedKeys.v19667, maskMove4), (EN.Certificate.SharedKeys.v22759, maskMove35), (EN.Certificate.SharedKeys.v23016, maskMove36), (EN.Certificate.SharedKeys.v23285, maskMove7), (EN.Certificate.SharedKeys.v23375, maskMove8), (EN.Certificate.SharedKeys.v25800, maskMove37), (EN.Certificate.SharedKeys.v25927, maskMove38), (EN.Certificate.SharedKeys.v26659, maskMove11), (EN.Certificate.SharedKeys.v26913, maskMove12), (EN.Certificate.SharedKeys.v30524, maskMove39), (EN.Certificate.SharedKeys.v30591, maskMove40), (EN.Certificate.SharedKeys.v31023, maskMove15), (EN.Certificate.SharedKeys.v31102, maskMove16), (EN.Certificate.SharedKeys.v27728, maskMove41), (EN.Certificate.SharedKeys.v28373, maskMove42), (EN.Certificate.SharedKeys.v27871, maskMove19), (EN.Certificate.SharedKeys.v29042, maskMove20), (EN.Certificate.SharedKeys.v31412, maskMove43), (EN.Certificate.SharedKeys.v31479, maskMove44), (EN.Certificate.SharedKeys.v31775, maskMove23), (EN.Certificate.SharedKeys.v31854, maskMove24), (EN.Certificate.SharedKeys.v33169, maskMove45), (EN.Certificate.SharedKeys.v33247, maskMove46), (EN.Certificate.SharedKeys.v33840, maskMove27), (EN.Certificate.SharedKeys.v33895, maskMove28), (EN.Certificate.SharedKeys.v34073, maskMove47), (EN.Certificate.SharedKeys.v34164, maskMove48), (EN.Certificate.SharedKeys.v34255, maskMove31), (EN.Certificate.SharedKeys.v34360, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-122945) 67108864, #[(⟨6, 763, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6894, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06441, maskMove0), (EN.Certificate.SharedKeys.v18516, maskMove49), (EN.Certificate.SharedKeys.v18741, maskMove50), (EN.Certificate.SharedKeys.v19554, maskMove5), (EN.Certificate.SharedKeys.v19764, maskMove6), (EN.Certificate.SharedKeys.v22759, maskMove35), (EN.Certificate.SharedKeys.v23016, maskMove36), (EN.Certificate.SharedKeys.v23285, maskMove7), (EN.Certificate.SharedKeys.v23375, maskMove8), (EN.Certificate.SharedKeys.v26165, maskMove51), (EN.Certificate.SharedKeys.v26321, maskMove52), (EN.Certificate.SharedKeys.v27017, maskMove13), (EN.Certificate.SharedKeys.v27124, maskMove14), (EN.Certificate.SharedKeys.v30524, maskMove39), (EN.Certificate.SharedKeys.v30591, maskMove40), (EN.Certificate.SharedKeys.v31023, maskMove15), (EN.Certificate.SharedKeys.v31102, maskMove16), (EN.Certificate.SharedKeys.v28482, maskMove53), (EN.Certificate.SharedKeys.v28593, maskMove54), (EN.Certificate.SharedKeys.v29142, maskMove21), (EN.Certificate.SharedKeys.v29275, maskMove22), (EN.Certificate.SharedKeys.v31412, maskMove43), (EN.Certificate.SharedKeys.v31479, maskMove44), (EN.Certificate.SharedKeys.v31775, maskMove23), (EN.Certificate.SharedKeys.v31854, maskMove24), (EN.Certificate.SharedKeys.v33381, maskMove55), (EN.Certificate.SharedKeys.v33459, maskMove56), (EN.Certificate.SharedKeys.v33940, maskMove29), (EN.Certificate.SharedKeys.v33991, maskMove30), (EN.Certificate.SharedKeys.v34073, maskMove47), (EN.Certificate.SharedKeys.v34164, maskMove48), (EN.Certificate.SharedKeys.v34255, maskMove31), (EN.Certificate.SharedKeys.v34360, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-161031) 67108864, #[(⟨6, 763, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 0, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39527, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06440, maskMove0), (EN.Certificate.SharedKeys.v21873, maskMove57), (EN.Certificate.SharedKeys.v22288, maskMove58), (EN.Certificate.SharedKeys.v24241, maskMove9), (EN.Certificate.SharedKeys.v24370, maskMove10), (EN.Certificate.SharedKeys.v25800, maskMove37), (EN.Certificate.SharedKeys.v25927, maskMove38), (EN.Certificate.SharedKeys.v26659, maskMove11), (EN.Certificate.SharedKeys.v26913, maskMove12), (EN.Certificate.SharedKeys.v26165, maskMove51), (EN.Certificate.SharedKeys.v26321, maskMove52), (EN.Certificate.SharedKeys.v27017, maskMove13), (EN.Certificate.SharedKeys.v27124, maskMove14), (EN.Certificate.SharedKeys.v30524, maskMove39), (EN.Certificate.SharedKeys.v30591, maskMove40), (EN.Certificate.SharedKeys.v31023, maskMove15), (EN.Certificate.SharedKeys.v31102, maskMove16), (EN.Certificate.SharedKeys.v32217, maskMove59), (EN.Certificate.SharedKeys.v32283, maskMove60), (EN.Certificate.SharedKeys.v32716, maskMove25), (EN.Certificate.SharedKeys.v32794, maskMove26), (EN.Certificate.SharedKeys.v33169, maskMove45), (EN.Certificate.SharedKeys.v33247, maskMove46), (EN.Certificate.SharedKeys.v33840, maskMove27), (EN.Certificate.SharedKeys.v33895, maskMove28), (EN.Certificate.SharedKeys.v33381, maskMove55), (EN.Certificate.SharedKeys.v33459, maskMove56), (EN.Certificate.SharedKeys.v33940, maskMove29), (EN.Certificate.SharedKeys.v33991, maskMove30), (EN.Certificate.SharedKeys.v34073, maskMove47), (EN.Certificate.SharedKeys.v34164, maskMove48), (EN.Certificate.SharedKeys.v34255, maskMove31), (EN.Certificate.SharedKeys.v34360, maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 1), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-20413) 8388608, #[(⟨6, 763, 0, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 0, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42221, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06439, maskMove0), (EN.Certificate.SharedKeys.v24713, maskMove61), (EN.Certificate.SharedKeys.v25197, maskMove62), (EN.Certificate.SharedKeys.v24934, maskMove17), (EN.Certificate.SharedKeys.v25395, maskMove18), (EN.Certificate.SharedKeys.v27728, maskMove41), (EN.Certificate.SharedKeys.v28373, maskMove42), (EN.Certificate.SharedKeys.v27871, maskMove19), (EN.Certificate.SharedKeys.v29042, maskMove20), (EN.Certificate.SharedKeys.v28482, maskMove53), (EN.Certificate.SharedKeys.v28593, maskMove54), (EN.Certificate.SharedKeys.v29142, maskMove21), (EN.Certificate.SharedKeys.v29275, maskMove22), (EN.Certificate.SharedKeys.v31412, maskMove43), (EN.Certificate.SharedKeys.v31479, maskMove44), (EN.Certificate.SharedKeys.v31775, maskMove23), (EN.Certificate.SharedKeys.v31854, maskMove24), (EN.Certificate.SharedKeys.v32217, maskMove59), (EN.Certificate.SharedKeys.v32283, maskMove60), (EN.Certificate.SharedKeys.v32716, maskMove25), (EN.Certificate.SharedKeys.v32794, maskMove26), (EN.Certificate.SharedKeys.v33169, maskMove45), (EN.Certificate.SharedKeys.v33247, maskMove46), (EN.Certificate.SharedKeys.v33840, maskMove27), (EN.Certificate.SharedKeys.v33895, maskMove28), (EN.Certificate.SharedKeys.v33381, maskMove55), (EN.Certificate.SharedKeys.v33459, maskMove56), (EN.Certificate.SharedKeys.v33940, maskMove29), (EN.Certificate.SharedKeys.v33991, maskMove30), (EN.Certificate.SharedKeys.v34073, maskMove47), (EN.Certificate.SharedKeys.v34164, maskMove48), (EN.Certificate.SharedKeys.v34255, maskMove31), (EN.Certificate.SharedKeys.v34360, maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-96947) 33554432, #[(⟨5, 223, 0, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 3, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02854, maskMove63), (EN.Certificate.SharedKeys.v06451, maskMove64), (EN.Certificate.SharedKeys.v07890, maskMove65), (EN.Certificate.SharedKeys.v10238, maskMove66), (EN.Certificate.SharedKeys.v10757, maskMove67), (EN.Certificate.SharedKeys.v10459, maskMove68), (EN.Certificate.SharedKeys.v11279, maskMove69), (EN.Certificate.SharedKeys.v13647, maskMove70), (EN.Certificate.SharedKeys.v14074, maskMove71), (EN.Certificate.SharedKeys.v12654, maskMove72), (EN.Certificate.SharedKeys.v13199, maskMove73), (EN.Certificate.SharedKeys.v13672, maskMove74), (EN.Certificate.SharedKeys.v14119, maskMove75), (EN.Certificate.SharedKeys.v14707, maskMove76), (EN.Certificate.SharedKeys.v14911, maskMove77), (EN.Certificate.SharedKeys.v15149, maskMove78), (EN.Certificate.SharedKeys.v15311, maskMove79)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (10597) 8388608, #[(⟨5, 223, 0, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 3, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02859, maskMove63), (EN.Certificate.SharedKeys.v05710, maskMove80), (EN.Certificate.SharedKeys.v07890, maskMove65), (EN.Certificate.SharedKeys.v07920, maskMove81), (EN.Certificate.SharedKeys.v10757, maskMove67), (EN.Certificate.SharedKeys.v10082, maskMove82), (EN.Certificate.SharedKeys.v11279, maskMove69), (EN.Certificate.SharedKeys.v13162, maskMove83), (EN.Certificate.SharedKeys.v14074, maskMove71), (EN.Certificate.SharedKeys.v10066, maskMove84), (EN.Certificate.SharedKeys.v13199, maskMove73), (EN.Certificate.SharedKeys.v11310, maskMove85), (EN.Certificate.SharedKeys.v14119, maskMove75), (EN.Certificate.SharedKeys.v14612, maskMove86), (EN.Certificate.SharedKeys.v14911, maskMove77), (EN.Certificate.SharedKeys.v14964, maskMove87), (EN.Certificate.SharedKeys.v15311, maskMove79)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-3177) 16777216, #[(⟨5, 223, 0, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 3, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 763, 5, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02853, maskMove63), (EN.Certificate.SharedKeys.v06596, maskMove88), (EN.Certificate.SharedKeys.v07920, maskMove81), (EN.Certificate.SharedKeys.v10238, maskMove66), (EN.Certificate.SharedKeys.v10757, maskMove67), (EN.Certificate.SharedKeys.v12612, maskMove89), (EN.Certificate.SharedKeys.v13162, maskMove83), (EN.Certificate.SharedKeys.v13647, maskMove70), (EN.Certificate.SharedKeys.v14074, maskMove71), (EN.Certificate.SharedKeys.v10631, maskMove90), (EN.Certificate.SharedKeys.v11310, maskMove85), (EN.Certificate.SharedKeys.v13672, maskMove74), (EN.Certificate.SharedKeys.v14119, maskMove75), (EN.Certificate.SharedKeys.v14729, maskMove91), (EN.Certificate.SharedKeys.v14964, maskMove87), (EN.Certificate.SharedKeys.v15149, maskMove78), (EN.Certificate.SharedKeys.v15311, maskMove79)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-1044809) 67108864, #[(⟨5, 223, 0, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 3, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 1781, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02852, maskMove63), (EN.Certificate.SharedKeys.v08821, maskMove92), (EN.Certificate.SharedKeys.v10082, maskMove82), (EN.Certificate.SharedKeys.v10459, maskMove68), (EN.Certificate.SharedKeys.v11279, maskMove69), (EN.Certificate.SharedKeys.v12612, maskMove89), (EN.Certificate.SharedKeys.v13162, maskMove83), (EN.Certificate.SharedKeys.v13647, maskMove70), (EN.Certificate.SharedKeys.v14074, maskMove71), (EN.Certificate.SharedKeys.v13507, maskMove93), (EN.Certificate.SharedKeys.v14612, maskMove86), (EN.Certificate.SharedKeys.v14707, maskMove76), (EN.Certificate.SharedKeys.v14911, maskMove77), (EN.Certificate.SharedKeys.v14729, maskMove91), (EN.Certificate.SharedKeys.v14964, maskMove87), (EN.Certificate.SharedKeys.v15149, maskMove78), (EN.Certificate.SharedKeys.v15311, maskMove79)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-11213) 4194304, #[(⟨5, 223, 0, 3, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 3, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 1781, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 1, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02851, maskMove63), (EN.Certificate.SharedKeys.v08687, maskMove94), (EN.Certificate.SharedKeys.v10066, maskMove84), (EN.Certificate.SharedKeys.v12654, maskMove72), (EN.Certificate.SharedKeys.v13199, maskMove73), (EN.Certificate.SharedKeys.v10631, maskMove90), (EN.Certificate.SharedKeys.v11310, maskMove85), (EN.Certificate.SharedKeys.v13672, maskMove74), (EN.Certificate.SharedKeys.v14119, maskMove75), (EN.Certificate.SharedKeys.v13507, maskMove93), (EN.Certificate.SharedKeys.v14612, maskMove86), (EN.Certificate.SharedKeys.v14707, maskMove76), (EN.Certificate.SharedKeys.v14911, maskMove77), (EN.Certificate.SharedKeys.v14729, maskMove91), (EN.Certificate.SharedKeys.v14964, maskMove87), (EN.Certificate.SharedKeys.v15149, maskMove78), (EN.Certificate.SharedKeys.v15311, maskMove79)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-346335) 33554432, #[(⟨6, 763, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06451, maskMove0), (EN.Certificate.SharedKeys.v16585, maskMove95), (EN.Certificate.SharedKeys.v17358, maskMove2), (EN.Certificate.SharedKeys.v18685, maskMove34), (EN.Certificate.SharedKeys.v19668, maskMove4), (EN.Certificate.SharedKeys.v18743, maskMove50), (EN.Certificate.SharedKeys.v19766, maskMove6), (EN.Certificate.SharedKeys.v23017, maskMove36), (EN.Certificate.SharedKeys.v23376, maskMove8), (EN.Certificate.SharedKeys.v22285, maskMove58), (EN.Certificate.SharedKeys.v24369, maskMove10), (EN.Certificate.SharedKeys.v25926, maskMove38), (EN.Certificate.SharedKeys.v26912, maskMove12), (EN.Certificate.SharedKeys.v26322, maskMove52), (EN.Certificate.SharedKeys.v27126, maskMove14), (EN.Certificate.SharedKeys.v30592, maskMove40), (EN.Certificate.SharedKeys.v31103, maskMove16), (EN.Certificate.SharedKeys.v25198, maskMove62), (EN.Certificate.SharedKeys.v25396, maskMove18), (EN.Certificate.SharedKeys.v28374, maskMove42), (EN.Certificate.SharedKeys.v29043, maskMove20), (EN.Certificate.SharedKeys.v28595, maskMove54), (EN.Certificate.SharedKeys.v29277, maskMove22), (EN.Certificate.SharedKeys.v31480, maskMove44), (EN.Certificate.SharedKeys.v31855, maskMove24), (EN.Certificate.SharedKeys.v32284, maskMove60), (EN.Certificate.SharedKeys.v32795, maskMove26), (EN.Certificate.SharedKeys.v33248, maskMove46), (EN.Certificate.SharedKeys.v33896, maskMove28), (EN.Certificate.SharedKeys.v33461, maskMove56), (EN.Certificate.SharedKeys.v33993, maskMove30), (EN.Certificate.SharedKeys.v34165, maskMove48), (EN.Certificate.SharedKeys.v34361, maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-1537241) 67108864, #[(⟨6, 763, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 0, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06450, maskMove0), (EN.Certificate.SharedKeys.v16972, maskMove1), (EN.Certificate.SharedKeys.v17358, maskMove2), (EN.Certificate.SharedKeys.v19472, maskMove3), (EN.Certificate.SharedKeys.v19668, maskMove4), (EN.Certificate.SharedKeys.v19557, maskMove5), (EN.Certificate.SharedKeys.v19766, maskMove6), (EN.Certificate.SharedKeys.v23286, maskMove7), (EN.Certificate.SharedKeys.v23376, maskMove8), (EN.Certificate.SharedKeys.v24240, maskMove9), (EN.Certificate.SharedKeys.v24369, maskMove10), (EN.Certificate.SharedKeys.v26658, maskMove11), (EN.Certificate.SharedKeys.v26912, maskMove12), (EN.Certificate.SharedKeys.v27018, maskMove13), (EN.Certificate.SharedKeys.v27126, maskMove14), (EN.Certificate.SharedKeys.v31024, maskMove15), (EN.Certificate.SharedKeys.v31103, maskMove16), (EN.Certificate.SharedKeys.v24935, maskMove17), (EN.Certificate.SharedKeys.v25396, maskMove18), (EN.Certificate.SharedKeys.v27872, maskMove19), (EN.Certificate.SharedKeys.v29043, maskMove20), (EN.Certificate.SharedKeys.v29144, maskMove21), (EN.Certificate.SharedKeys.v29277, maskMove22), (EN.Certificate.SharedKeys.v31776, maskMove23), (EN.Certificate.SharedKeys.v31855, maskMove24), (EN.Certificate.SharedKeys.v32717, maskMove25), (EN.Certificate.SharedKeys.v32795, maskMove26), (EN.Certificate.SharedKeys.v33841, maskMove27), (EN.Certificate.SharedKeys.v33896, maskMove28), (EN.Certificate.SharedKeys.v33942, maskMove29), (EN.Certificate.SharedKeys.v33993, maskMove30), (EN.Certificate.SharedKeys.v34256, maskMove31), (EN.Certificate.SharedKeys.v34361, maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (142445) 67108864, #[(⟨6, 763, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 0, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6891, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06449, maskMove0), (EN.Certificate.SharedKeys.v18418, maskMove33), (EN.Certificate.SharedKeys.v18685, maskMove34), (EN.Certificate.SharedKeys.v19472, maskMove3), (EN.Certificate.SharedKeys.v19668, maskMove4), (EN.Certificate.SharedKeys.v22760, maskMove35), (EN.Certificate.SharedKeys.v23017, maskMove36), (EN.Certificate.SharedKeys.v23286, maskMove7), (EN.Certificate.SharedKeys.v23376, maskMove8), (EN.Certificate.SharedKeys.v25799, maskMove37), (EN.Certificate.SharedKeys.v25926, maskMove38), (EN.Certificate.SharedKeys.v26658, maskMove11), (EN.Certificate.SharedKeys.v26912, maskMove12), (EN.Certificate.SharedKeys.v30525, maskMove39), (EN.Certificate.SharedKeys.v30592, maskMove40), (EN.Certificate.SharedKeys.v31024, maskMove15), (EN.Certificate.SharedKeys.v31103, maskMove16), (EN.Certificate.SharedKeys.v27729, maskMove41), (EN.Certificate.SharedKeys.v28374, maskMove42), (EN.Certificate.SharedKeys.v27872, maskMove19), (EN.Certificate.SharedKeys.v29043, maskMove20), (EN.Certificate.SharedKeys.v31413, maskMove43), (EN.Certificate.SharedKeys.v31480, maskMove44), (EN.Certificate.SharedKeys.v31776, maskMove23), (EN.Certificate.SharedKeys.v31855, maskMove24), (EN.Certificate.SharedKeys.v33170, maskMove45), (EN.Certificate.SharedKeys.v33248, maskMove46), (EN.Certificate.SharedKeys.v33841, maskMove27), (EN.Certificate.SharedKeys.v33896, maskMove28), (EN.Certificate.SharedKeys.v34074, maskMove47), (EN.Certificate.SharedKeys.v34165, maskMove48), (EN.Certificate.SharedKeys.v34256, maskMove31), (EN.Certificate.SharedKeys.v34361, maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-95399) 16777216, #[(⟨6, 763, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6894, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06448, maskMove0), (EN.Certificate.SharedKeys.v18520, maskMove49), (EN.Certificate.SharedKeys.v18743, maskMove50), (EN.Certificate.SharedKeys.v19557, maskMove5), (EN.Certificate.SharedKeys.v19766, maskMove6), (EN.Certificate.SharedKeys.v22760, maskMove35), (EN.Certificate.SharedKeys.v23017, maskMove36), (EN.Certificate.SharedKeys.v23286, maskMove7), (EN.Certificate.SharedKeys.v23376, maskMove8), (EN.Certificate.SharedKeys.v26168, maskMove51), (EN.Certificate.SharedKeys.v26322, maskMove52), (EN.Certificate.SharedKeys.v27018, maskMove13), (EN.Certificate.SharedKeys.v27126, maskMove14), (EN.Certificate.SharedKeys.v30525, maskMove39), (EN.Certificate.SharedKeys.v30592, maskMove40), (EN.Certificate.SharedKeys.v31024, maskMove15), (EN.Certificate.SharedKeys.v31103, maskMove16), (EN.Certificate.SharedKeys.v28484, maskMove53), (EN.Certificate.SharedKeys.v28595, maskMove54), (EN.Certificate.SharedKeys.v29144, maskMove21), (EN.Certificate.SharedKeys.v29277, maskMove22), (EN.Certificate.SharedKeys.v31413, maskMove43), (EN.Certificate.SharedKeys.v31480, maskMove44), (EN.Certificate.SharedKeys.v31776, maskMove23), (EN.Certificate.SharedKeys.v31855, maskMove24), (EN.Certificate.SharedKeys.v33383, maskMove55), (EN.Certificate.SharedKeys.v33461, maskMove56), (EN.Certificate.SharedKeys.v33942, maskMove29), (EN.Certificate.SharedKeys.v33993, maskMove30), (EN.Certificate.SharedKeys.v34074, maskMove47), (EN.Certificate.SharedKeys.v34165, maskMove48), (EN.Certificate.SharedKeys.v34256, maskMove31), (EN.Certificate.SharedKeys.v34361, maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (208299) 67108864, #[(⟨6, 763, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39527, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06447, maskMove0), (EN.Certificate.SharedKeys.v21870, maskMove57), (EN.Certificate.SharedKeys.v22285, maskMove58), (EN.Certificate.SharedKeys.v24240, maskMove9), (EN.Certificate.SharedKeys.v24369, maskMove10), (EN.Certificate.SharedKeys.v25799, maskMove37), (EN.Certificate.SharedKeys.v25926, maskMove38), (EN.Certificate.SharedKeys.v26658, maskMove11), (EN.Certificate.SharedKeys.v26912, maskMove12), (EN.Certificate.SharedKeys.v26168, maskMove51), (EN.Certificate.SharedKeys.v26322, maskMove52), (EN.Certificate.SharedKeys.v27018, maskMove13), (EN.Certificate.SharedKeys.v27126, maskMove14), (EN.Certificate.SharedKeys.v30525, maskMove39), (EN.Certificate.SharedKeys.v30592, maskMove40), (EN.Certificate.SharedKeys.v31024, maskMove15), (EN.Certificate.SharedKeys.v31103, maskMove16), (EN.Certificate.SharedKeys.v32218, maskMove59), (EN.Certificate.SharedKeys.v32284, maskMove60), (EN.Certificate.SharedKeys.v32717, maskMove25), (EN.Certificate.SharedKeys.v32795, maskMove26), (EN.Certificate.SharedKeys.v33170, maskMove45), (EN.Certificate.SharedKeys.v33248, maskMove46), (EN.Certificate.SharedKeys.v33841, maskMove27), (EN.Certificate.SharedKeys.v33896, maskMove28), (EN.Certificate.SharedKeys.v33383, maskMove55), (EN.Certificate.SharedKeys.v33461, maskMove56), (EN.Certificate.SharedKeys.v33942, maskMove29), (EN.Certificate.SharedKeys.v33993, maskMove30), (EN.Certificate.SharedKeys.v34074, maskMove47), (EN.Certificate.SharedKeys.v34165, maskMove48), (EN.Certificate.SharedKeys.v34256, maskMove31), (EN.Certificate.SharedKeys.v34361, maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-581657) 33554432, #[(⟨6, 763, 0, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42221, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06446, maskMove0), (EN.Certificate.SharedKeys.v24714, maskMove61), (EN.Certificate.SharedKeys.v25198, maskMove62), (EN.Certificate.SharedKeys.v24935, maskMove17), (EN.Certificate.SharedKeys.v25396, maskMove18), (EN.Certificate.SharedKeys.v27729, maskMove41), (EN.Certificate.SharedKeys.v28374, maskMove42), (EN.Certificate.SharedKeys.v27872, maskMove19), (EN.Certificate.SharedKeys.v29043, maskMove20), (EN.Certificate.SharedKeys.v28484, maskMove53), (EN.Certificate.SharedKeys.v28595, maskMove54), (EN.Certificate.SharedKeys.v29144, maskMove21), (EN.Certificate.SharedKeys.v29277, maskMove22), (EN.Certificate.SharedKeys.v31413, maskMove43), (EN.Certificate.SharedKeys.v31480, maskMove44), (EN.Certificate.SharedKeys.v31776, maskMove23), (EN.Certificate.SharedKeys.v31855, maskMove24), (EN.Certificate.SharedKeys.v32218, maskMove59), (EN.Certificate.SharedKeys.v32284, maskMove60), (EN.Certificate.SharedKeys.v32717, maskMove25), (EN.Certificate.SharedKeys.v32795, maskMove26), (EN.Certificate.SharedKeys.v33170, maskMove45), (EN.Certificate.SharedKeys.v33248, maskMove46), (EN.Certificate.SharedKeys.v33841, maskMove27), (EN.Certificate.SharedKeys.v33896, maskMove28), (EN.Certificate.SharedKeys.v33383, maskMove55), (EN.Certificate.SharedKeys.v33461, maskMove56), (EN.Certificate.SharedKeys.v33942, maskMove29), (EN.Certificate.SharedKeys.v33993, maskMove30), (EN.Certificate.SharedKeys.v34074, maskMove47), (EN.Certificate.SharedKeys.v34165, maskMove48), (EN.Certificate.SharedKeys.v34256, maskMove31), (EN.Certificate.SharedKeys.v34361, maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 5 row15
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

end EN.Certificate.ReplayDegreeRows.Rows07376
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07392

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 3
  source := 223
  destination := 223
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 4
  source := 943
  destination := 763
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 959
  destination := 959
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 4
  source := 2991
  destination := 1915
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 4
  source := 3007
  destination := 1919
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 4
  source := 9135
  destination := 1917
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 9151
  destination := 2015
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 4
  source := 11183
  destination := 6011
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 4
  source := 11199
  destination := 6015
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 4
  source := 17327
  destination := 5943
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 17343
  destination := 5951
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 19375
  destination := 6011
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 19391
  destination := 6015
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 4
  source := 25519
  destination := 7101
  witness := ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 25535
  destination := 7103
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 4
  source := 27567
  destination := 7166
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 4
  source := 27583
  destination := 7167
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 4
  source := 703
  destination := 703
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 2751
  destination := 959
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 8895
  destination := 1887
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 10943
  destination := 5951
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 17087
  destination := 1887
  witness := ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 19135
  destination := 2015
  witness := ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 25279
  destination := 7071
  witness := ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 27327
  destination := 7103
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 2735
  destination := 763
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 4
  source := 10927
  destination := 5943
  witness := ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 4
  source := 19119
  destination := 1917
  witness := ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 4
  source := 27311
  destination := 7101
  witness := ⟨#[1, 5, 0, 4, 2, 3], #[2, 0, 4, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 4
  source := 8879
  destination := 1781
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 4
  source := 25263
  destination := 6010
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 4
  source := 17071
  destination := 1781
  witness := ⟨#[1, 3, 2, 4, 0, 5], #[4, 0, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 4
  source := 763
  destination := 763
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 2555
  destination := 2555
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 3579
  destination := 3067
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 18939
  destination := 6907
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 19963
  destination := 7159
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 133627
  destination := 6909
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 134651
  destination := 7165
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 150011
  destination := 39675
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 151035
  destination := 39927
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 526843
  destination := 39543
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 527867
  destination := 41967
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 543227
  destination := 43887
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 544251
  destination := 44015
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 657915
  destination := 43901
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 658939
  destination := 44027
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 674299
  destination := 48055
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 675323
  destination := 48119
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1051131
  destination := 42423
  witness := ⟨#[0, 1, 3, 4, 6, 2, 5], #[0, 1, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1052155
  destination := 42487
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1067515
  destination := 44471
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1068539
  destination := 44535
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1182203
  destination := 44475
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1183227
  destination := 44539
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1198587
  destination := 48567
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1199611
  destination := 48631
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1575419
  destination := 48695
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1576443
  destination := 48759
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1591803
  destination := 48823
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1592827
  destination := 48887
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1706491
  destination := 48827
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1707515
  destination := 48891
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1722875
  destination := 48893
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 1723899
  destination := 48895
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 3547
  destination := 2927
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 19931
  destination := 7155
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 134619
  destination := 7157
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 151003
  destination := 39923
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 527835
  destination := 41959
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 544219
  destination := 44011
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 658907
  destination := 44025
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 675291
  destination := 48117
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1052123
  destination := 42235
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1068507
  destination := 44407
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 1183195
  destination := 44537
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 1199579
  destination := 48629
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1576411
  destination := 48758
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1592795
  destination := 48886
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1707483
  destination := 48890
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1723867
  destination := 48894
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 18907
  destination := 6891
  witness := ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 149979
  destination := 39667
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 543195
  destination := 43879
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 674267
  destination := 48053
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1067483
  destination := 44403
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 1198555
  destination := 48565
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1591771
  destination := 48822
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1722843
  destination := 48892
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 133595
  destination := 6894
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 657883
  destination := 43894
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 1182171
  destination := 44473
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 1706459
  destination := 48826
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 526811
  destination := 39527
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 1575387
  destination := 48694
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 1051099
  destination := 42221
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 2991
  destination := 1915
  witness := ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 19375
  destination := 6011
  witness := ⟨#[1, 2, 0, 5, 3, 4], #[2, 0, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 27327
  destination := 7103
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 4
  source := 25279
  destination := 7071
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 3
  source := 223
  destination := 223
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 4
  source := 17327
  destination := 5943
  witness := ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-547701) 16777216, #[(⟨5, 223, 0, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 7, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 763, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02917, maskMove0), (EN.Certificate.SharedKeys.v06458, maskMove1), (EN.Certificate.SharedKeys.v07909, maskMove2), (EN.Certificate.SharedKeys.v10246, maskMove3), (EN.Certificate.SharedKeys.v10792, maskMove4), (EN.Certificate.SharedKeys.v10466, maskMove5), (EN.Certificate.SharedKeys.v11299, maskMove6), (EN.Certificate.SharedKeys.v13655, maskMove7), (EN.Certificate.SharedKeys.v14100, maskMove8), (EN.Certificate.SharedKeys.v12668, maskMove9), (EN.Certificate.SharedKeys.v13217, maskMove10), (EN.Certificate.SharedKeys.v13698, maskMove11), (EN.Certificate.SharedKeys.v14147, maskMove12), (EN.Certificate.SharedKeys.v14719, maskMove13), (EN.Certificate.SharedKeys.v14953, maskMove14), (EN.Certificate.SharedKeys.v15194, maskMove15), (EN.Certificate.SharedKeys.v15356, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-4020531) 67108864, #[(⟨5, 223, 0, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 7, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 703, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02922, maskMove0), (EN.Certificate.SharedKeys.v05738, maskMove17), (EN.Certificate.SharedKeys.v07909, maskMove2), (EN.Certificate.SharedKeys.v07940, maskMove18), (EN.Certificate.SharedKeys.v10792, maskMove4), (EN.Certificate.SharedKeys.v10103, maskMove19), (EN.Certificate.SharedKeys.v11299, maskMove6), (EN.Certificate.SharedKeys.v13181, maskMove20), (EN.Certificate.SharedKeys.v14100, maskMove8), (EN.Certificate.SharedKeys.v10134, maskMove21), (EN.Certificate.SharedKeys.v13217, maskMove10), (EN.Certificate.SharedKeys.v11377, maskMove22), (EN.Certificate.SharedKeys.v14147, maskMove12), (EN.Certificate.SharedKeys.v14632, maskMove23), (EN.Certificate.SharedKeys.v14953, maskMove14), (EN.Certificate.SharedKeys.v15005, maskMove24), (EN.Certificate.SharedKeys.v15356, maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-739679) 67108864, #[(⟨5, 223, 0, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 7, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 763, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02916, maskMove0), (EN.Certificate.SharedKeys.v06526, maskMove25), (EN.Certificate.SharedKeys.v07940, maskMove18), (EN.Certificate.SharedKeys.v10246, maskMove3), (EN.Certificate.SharedKeys.v10792, maskMove4), (EN.Certificate.SharedKeys.v12630, maskMove26), (EN.Certificate.SharedKeys.v13181, maskMove20), (EN.Certificate.SharedKeys.v13655, maskMove7), (EN.Certificate.SharedKeys.v14100, maskMove8), (EN.Certificate.SharedKeys.v10596, maskMove27), (EN.Certificate.SharedKeys.v11377, maskMove22), (EN.Certificate.SharedKeys.v13698, maskMove11), (EN.Certificate.SharedKeys.v14147, maskMove12), (EN.Certificate.SharedKeys.v14802, maskMove28), (EN.Certificate.SharedKeys.v15005, maskMove24), (EN.Certificate.SharedKeys.v15194, maskMove15), (EN.Certificate.SharedKeys.v15356, maskMove16)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-74879) 16777216, #[(⟨5, 223, 0, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 1781, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 0, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02915, maskMove0), (EN.Certificate.SharedKeys.v08730, maskMove29), (EN.Certificate.SharedKeys.v10103, maskMove19), (EN.Certificate.SharedKeys.v10466, maskMove5), (EN.Certificate.SharedKeys.v11299, maskMove6), (EN.Certificate.SharedKeys.v12630, maskMove26), (EN.Certificate.SharedKeys.v13181, maskMove20), (EN.Certificate.SharedKeys.v13655, maskMove7), (EN.Certificate.SharedKeys.v14100, maskMove8), (EN.Certificate.SharedKeys.v13548, maskMove30), (EN.Certificate.SharedKeys.v14632, maskMove23), (EN.Certificate.SharedKeys.v14719, maskMove13), (EN.Certificate.SharedKeys.v14953, maskMove14), (EN.Certificate.SharedKeys.v14802, maskMove28), (EN.Certificate.SharedKeys.v15005, maskMove24), (EN.Certificate.SharedKeys.v15194, maskMove15), (EN.Certificate.SharedKeys.v15356, maskMove16)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-589081) 67108864, #[(⟨5, 223, 0, 7, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 223, 0, 7, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 1781, 6, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 0, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02914, maskMove0), (EN.Certificate.SharedKeys.v08862, maskMove31), (EN.Certificate.SharedKeys.v10134, maskMove21), (EN.Certificate.SharedKeys.v12668, maskMove9), (EN.Certificate.SharedKeys.v13217, maskMove10), (EN.Certificate.SharedKeys.v10596, maskMove27), (EN.Certificate.SharedKeys.v11377, maskMove22), (EN.Certificate.SharedKeys.v13698, maskMove11), (EN.Certificate.SharedKeys.v14147, maskMove12), (EN.Certificate.SharedKeys.v13548, maskMove30), (EN.Certificate.SharedKeys.v14632, maskMove23), (EN.Certificate.SharedKeys.v14719, maskMove13), (EN.Certificate.SharedKeys.v14953, maskMove14), (EN.Certificate.SharedKeys.v14802, maskMove28), (EN.Certificate.SharedKeys.v15005, maskMove24), (EN.Certificate.SharedKeys.v15194, maskMove15), (EN.Certificate.SharedKeys.v15356, maskMove16)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-2709783) 67108864, #[(⟨6, 763, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06458, maskMove32), (EN.Certificate.SharedKeys.v16586, maskMove33), (EN.Certificate.SharedKeys.v17359, maskMove34), (EN.Certificate.SharedKeys.v18686, maskMove35), (EN.Certificate.SharedKeys.v19670, maskMove36), (EN.Certificate.SharedKeys.v18744, maskMove37), (EN.Certificate.SharedKeys.v19767, maskMove38), (EN.Certificate.SharedKeys.v23018, maskMove39), (EN.Certificate.SharedKeys.v23378, maskMove40), (EN.Certificate.SharedKeys.v22289, maskMove41), (EN.Certificate.SharedKeys.v24371, maskMove42), (EN.Certificate.SharedKeys.v25929, maskMove43), (EN.Certificate.SharedKeys.v26915, maskMove44), (EN.Certificate.SharedKeys.v26325, maskMove45), (EN.Certificate.SharedKeys.v27129, maskMove46), (EN.Certificate.SharedKeys.v30596, maskMove47), (EN.Certificate.SharedKeys.v31107, maskMove48), (EN.Certificate.SharedKeys.v25200, maskMove49), (EN.Certificate.SharedKeys.v25397, maskMove50), (EN.Certificate.SharedKeys.v28377, maskMove51), (EN.Certificate.SharedKeys.v29045, maskMove52), (EN.Certificate.SharedKeys.v28598, maskMove53), (EN.Certificate.SharedKeys.v29280, maskMove54), (EN.Certificate.SharedKeys.v31484, maskMove55), (EN.Certificate.SharedKeys.v31859, maskMove56), (EN.Certificate.SharedKeys.v32285, maskMove57), (EN.Certificate.SharedKeys.v32796, maskMove58), (EN.Certificate.SharedKeys.v33249, maskMove59), (EN.Certificate.SharedKeys.v33897, maskMove60), (EN.Certificate.SharedKeys.v33462, maskMove61), (EN.Certificate.SharedKeys.v33994, maskMove62), (EN.Certificate.SharedKeys.v34166, maskMove63), (EN.Certificate.SharedKeys.v34362, maskMove64)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-150283) 33554432, #[(⟨6, 763, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06457, maskMove32), (EN.Certificate.SharedKeys.v16977, maskMove65), (EN.Certificate.SharedKeys.v17359, maskMove34), (EN.Certificate.SharedKeys.v19473, maskMove66), (EN.Certificate.SharedKeys.v19670, maskMove36), (EN.Certificate.SharedKeys.v19558, maskMove67), (EN.Certificate.SharedKeys.v19767, maskMove38), (EN.Certificate.SharedKeys.v23287, maskMove68), (EN.Certificate.SharedKeys.v23378, maskMove40), (EN.Certificate.SharedKeys.v24242, maskMove69), (EN.Certificate.SharedKeys.v24371, maskMove42), (EN.Certificate.SharedKeys.v26661, maskMove70), (EN.Certificate.SharedKeys.v26915, maskMove44), (EN.Certificate.SharedKeys.v27020, maskMove71), (EN.Certificate.SharedKeys.v27129, maskMove46), (EN.Certificate.SharedKeys.v31028, maskMove72), (EN.Certificate.SharedKeys.v31107, maskMove48), (EN.Certificate.SharedKeys.v24939, maskMove73), (EN.Certificate.SharedKeys.v25397, maskMove50), (EN.Certificate.SharedKeys.v27877, maskMove74), (EN.Certificate.SharedKeys.v29045, maskMove52), (EN.Certificate.SharedKeys.v29147, maskMove75), (EN.Certificate.SharedKeys.v29280, maskMove54), (EN.Certificate.SharedKeys.v31780, maskMove76), (EN.Certificate.SharedKeys.v31859, maskMove56), (EN.Certificate.SharedKeys.v32718, maskMove77), (EN.Certificate.SharedKeys.v32796, maskMove58), (EN.Certificate.SharedKeys.v33842, maskMove78), (EN.Certificate.SharedKeys.v33897, maskMove60), (EN.Certificate.SharedKeys.v33943, maskMove79), (EN.Certificate.SharedKeys.v33994, maskMove62), (EN.Certificate.SharedKeys.v34257, maskMove80), (EN.Certificate.SharedKeys.v34362, maskMove64)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-373761) 33554432, #[(⟨6, 763, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6891, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06456, maskMove32), (EN.Certificate.SharedKeys.v18415, maskMove81), (EN.Certificate.SharedKeys.v18686, maskMove35), (EN.Certificate.SharedKeys.v19473, maskMove66), (EN.Certificate.SharedKeys.v19670, maskMove36), (EN.Certificate.SharedKeys.v22761, maskMove82), (EN.Certificate.SharedKeys.v23018, maskMove39), (EN.Certificate.SharedKeys.v23287, maskMove68), (EN.Certificate.SharedKeys.v23378, maskMove40), (EN.Certificate.SharedKeys.v25798, maskMove83), (EN.Certificate.SharedKeys.v25929, maskMove43), (EN.Certificate.SharedKeys.v26661, maskMove70), (EN.Certificate.SharedKeys.v26915, maskMove44), (EN.Certificate.SharedKeys.v30529, maskMove84), (EN.Certificate.SharedKeys.v30596, maskMove47), (EN.Certificate.SharedKeys.v31028, maskMove72), (EN.Certificate.SharedKeys.v31107, maskMove48), (EN.Certificate.SharedKeys.v27734, maskMove85), (EN.Certificate.SharedKeys.v28377, maskMove51), (EN.Certificate.SharedKeys.v27877, maskMove74), (EN.Certificate.SharedKeys.v29045, maskMove52), (EN.Certificate.SharedKeys.v31417, maskMove86), (EN.Certificate.SharedKeys.v31484, maskMove55), (EN.Certificate.SharedKeys.v31780, maskMove76), (EN.Certificate.SharedKeys.v31859, maskMove56), (EN.Certificate.SharedKeys.v33171, maskMove87), (EN.Certificate.SharedKeys.v33249, maskMove59), (EN.Certificate.SharedKeys.v33842, maskMove78), (EN.Certificate.SharedKeys.v33897, maskMove60), (EN.Certificate.SharedKeys.v34075, maskMove88), (EN.Certificate.SharedKeys.v34166, maskMove63), (EN.Certificate.SharedKeys.v34257, maskMove80), (EN.Certificate.SharedKeys.v34362, maskMove64)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (66493) 67108864, #[(⟨6, 763, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6894, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06455, maskMove32), (EN.Certificate.SharedKeys.v18517, maskMove89), (EN.Certificate.SharedKeys.v18744, maskMove37), (EN.Certificate.SharedKeys.v19558, maskMove67), (EN.Certificate.SharedKeys.v19767, maskMove38), (EN.Certificate.SharedKeys.v22761, maskMove82), (EN.Certificate.SharedKeys.v23018, maskMove39), (EN.Certificate.SharedKeys.v23287, maskMove68), (EN.Certificate.SharedKeys.v23378, maskMove40), (EN.Certificate.SharedKeys.v26167, maskMove90), (EN.Certificate.SharedKeys.v26325, maskMove45), (EN.Certificate.SharedKeys.v27020, maskMove71), (EN.Certificate.SharedKeys.v27129, maskMove46), (EN.Certificate.SharedKeys.v30529, maskMove84), (EN.Certificate.SharedKeys.v30596, maskMove47), (EN.Certificate.SharedKeys.v31028, maskMove72), (EN.Certificate.SharedKeys.v31107, maskMove48), (EN.Certificate.SharedKeys.v28487, maskMove91), (EN.Certificate.SharedKeys.v28598, maskMove53), (EN.Certificate.SharedKeys.v29147, maskMove75), (EN.Certificate.SharedKeys.v29280, maskMove54), (EN.Certificate.SharedKeys.v31417, maskMove86), (EN.Certificate.SharedKeys.v31484, maskMove55), (EN.Certificate.SharedKeys.v31780, maskMove76), (EN.Certificate.SharedKeys.v31859, maskMove56), (EN.Certificate.SharedKeys.v33384, maskMove92), (EN.Certificate.SharedKeys.v33462, maskMove61), (EN.Certificate.SharedKeys.v33943, maskMove79), (EN.Certificate.SharedKeys.v33994, maskMove62), (EN.Certificate.SharedKeys.v34075, maskMove88), (EN.Certificate.SharedKeys.v34166, maskMove63), (EN.Certificate.SharedKeys.v34257, maskMove80), (EN.Certificate.SharedKeys.v34362, maskMove64)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (241879) 67108864, #[(⟨6, 763, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39527, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06454, maskMove32), (EN.Certificate.SharedKeys.v21874, maskMove93), (EN.Certificate.SharedKeys.v22289, maskMove41), (EN.Certificate.SharedKeys.v24242, maskMove69), (EN.Certificate.SharedKeys.v24371, maskMove42), (EN.Certificate.SharedKeys.v25798, maskMove83), (EN.Certificate.SharedKeys.v25929, maskMove43), (EN.Certificate.SharedKeys.v26661, maskMove70), (EN.Certificate.SharedKeys.v26915, maskMove44), (EN.Certificate.SharedKeys.v26167, maskMove90), (EN.Certificate.SharedKeys.v26325, maskMove45), (EN.Certificate.SharedKeys.v27020, maskMove71), (EN.Certificate.SharedKeys.v27129, maskMove46), (EN.Certificate.SharedKeys.v30529, maskMove84), (EN.Certificate.SharedKeys.v30596, maskMove47), (EN.Certificate.SharedKeys.v31028, maskMove72), (EN.Certificate.SharedKeys.v31107, maskMove48), (EN.Certificate.SharedKeys.v32219, maskMove94), (EN.Certificate.SharedKeys.v32285, maskMove57), (EN.Certificate.SharedKeys.v32718, maskMove77), (EN.Certificate.SharedKeys.v32796, maskMove58), (EN.Certificate.SharedKeys.v33171, maskMove87), (EN.Certificate.SharedKeys.v33249, maskMove59), (EN.Certificate.SharedKeys.v33842, maskMove78), (EN.Certificate.SharedKeys.v33897, maskMove60), (EN.Certificate.SharedKeys.v33384, maskMove92), (EN.Certificate.SharedKeys.v33462, maskMove61), (EN.Certificate.SharedKeys.v33943, maskMove79), (EN.Certificate.SharedKeys.v33994, maskMove62), (EN.Certificate.SharedKeys.v34075, maskMove88), (EN.Certificate.SharedKeys.v34166, maskMove63), (EN.Certificate.SharedKeys.v34257, maskMove80), (EN.Certificate.SharedKeys.v34362, maskMove64)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-1099055) 67108864, #[(⟨6, 763, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42221, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06453, maskMove32), (EN.Certificate.SharedKeys.v24719, maskMove95), (EN.Certificate.SharedKeys.v25200, maskMove49), (EN.Certificate.SharedKeys.v24939, maskMove73), (EN.Certificate.SharedKeys.v25397, maskMove50), (EN.Certificate.SharedKeys.v27734, maskMove85), (EN.Certificate.SharedKeys.v28377, maskMove51), (EN.Certificate.SharedKeys.v27877, maskMove74), (EN.Certificate.SharedKeys.v29045, maskMove52), (EN.Certificate.SharedKeys.v28487, maskMove91), (EN.Certificate.SharedKeys.v28598, maskMove53), (EN.Certificate.SharedKeys.v29147, maskMove75), (EN.Certificate.SharedKeys.v29280, maskMove54), (EN.Certificate.SharedKeys.v31417, maskMove86), (EN.Certificate.SharedKeys.v31484, maskMove55), (EN.Certificate.SharedKeys.v31780, maskMove76), (EN.Certificate.SharedKeys.v31859, maskMove56), (EN.Certificate.SharedKeys.v32219, maskMove94), (EN.Certificate.SharedKeys.v32285, maskMove57), (EN.Certificate.SharedKeys.v32718, maskMove77), (EN.Certificate.SharedKeys.v32796, maskMove58), (EN.Certificate.SharedKeys.v33171, maskMove87), (EN.Certificate.SharedKeys.v33249, maskMove59), (EN.Certificate.SharedKeys.v33842, maskMove78), (EN.Certificate.SharedKeys.v33897, maskMove60), (EN.Certificate.SharedKeys.v33384, maskMove92), (EN.Certificate.SharedKeys.v33462, maskMove61), (EN.Certificate.SharedKeys.v33943, maskMove79), (EN.Certificate.SharedKeys.v33994, maskMove62), (EN.Certificate.SharedKeys.v34075, maskMove88), (EN.Certificate.SharedKeys.v34166, maskMove63), (EN.Certificate.SharedKeys.v34257, maskMove80), (EN.Certificate.SharedKeys.v34362, maskMove64)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨223, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-162865) 33554432, #[(⟨5, 223, 4, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 223, 4, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 763, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03028, maskMove0), (EN.Certificate.SharedKeys.v06465, maskMove25), (EN.Certificate.SharedKeys.v08026, maskMove18), (EN.Certificate.SharedKeys.v10220, maskMove96), (EN.Certificate.SharedKeys.v10875, maskMove4), (EN.Certificate.SharedKeys.v12677, maskMove26), (EN.Certificate.SharedKeys.v13322, maskMove20), (EN.Certificate.SharedKeys.v13665, maskMove7), (EN.Certificate.SharedKeys.v14245, maskMove8), (EN.Certificate.SharedKeys.v10480, maskMove27), (EN.Certificate.SharedKeys.v11426, maskMove22), (EN.Certificate.SharedKeys.v13667, maskMove97), (EN.Certificate.SharedKeys.v14246, maskMove12), (EN.Certificate.SharedKeys.v14832, maskMove28), (EN.Certificate.SharedKeys.v15074, maskMove98), (EN.Certificate.SharedKeys.v15242, maskMove15), (EN.Certificate.SharedKeys.v15404, maskMove16)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨223, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-538911) 67108864, #[(⟨5, 223, 4, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 223, 4, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7071, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03032, maskMove0), (EN.Certificate.SharedKeys.v05800, maskMove17), (EN.Certificate.SharedKeys.v08025, maskMove2), (EN.Certificate.SharedKeys.v08026, maskMove18), (EN.Certificate.SharedKeys.v10875, maskMove4), (EN.Certificate.SharedKeys.v10181, maskMove19), (EN.Certificate.SharedKeys.v11424, maskMove6), (EN.Certificate.SharedKeys.v13322, maskMove20), (EN.Certificate.SharedKeys.v14245, maskMove8), (EN.Certificate.SharedKeys.v10183, maskMove21), (EN.Certificate.SharedKeys.v13323, maskMove10), (EN.Certificate.SharedKeys.v11426, maskMove22), (EN.Certificate.SharedKeys.v14246, maskMove12), (EN.Certificate.SharedKeys.v14636, maskMove99), (EN.Certificate.SharedKeys.v15071, maskMove14), (EN.Certificate.SharedKeys.v15074, maskMove98), (EN.Certificate.SharedKeys.v15404, maskMove16)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨223, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-725531) 33554432, #[(⟨5, 223, 4, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 223, 4, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 763, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03029, maskMove100), (EN.Certificate.SharedKeys.v06463, maskMove1), (EN.Certificate.SharedKeys.v08025, maskMove2), (EN.Certificate.SharedKeys.v10220, maskMove96), (EN.Certificate.SharedKeys.v10875, maskMove4), (EN.Certificate.SharedKeys.v10477, maskMove5), (EN.Certificate.SharedKeys.v11424, maskMove6), (EN.Certificate.SharedKeys.v13665, maskMove7), (EN.Certificate.SharedKeys.v14245, maskMove8), (EN.Certificate.SharedKeys.v12674, maskMove101), (EN.Certificate.SharedKeys.v13323, maskMove10), (EN.Certificate.SharedKeys.v13667, maskMove97), (EN.Certificate.SharedKeys.v14246, maskMove12), (EN.Certificate.SharedKeys.v14827, maskMove13), (EN.Certificate.SharedKeys.v15071, maskMove14), (EN.Certificate.SharedKeys.v15242, maskMove15), (EN.Certificate.SharedKeys.v15404, maskMove16)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨223, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-353585) 33554432, #[(⟨5, 223, 4, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 223, 4, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1781, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03026, maskMove0), (EN.Certificate.SharedKeys.v08891, maskMove31), (EN.Certificate.SharedKeys.v10183, maskMove21), (EN.Certificate.SharedKeys.v12674, maskMove101), (EN.Certificate.SharedKeys.v13323, maskMove10), (EN.Certificate.SharedKeys.v10480, maskMove27), (EN.Certificate.SharedKeys.v11426, maskMove22), (EN.Certificate.SharedKeys.v13667, maskMove97), (EN.Certificate.SharedKeys.v14246, maskMove12), (EN.Certificate.SharedKeys.v13620, maskMove30), (EN.Certificate.SharedKeys.v14636, maskMove99), (EN.Certificate.SharedKeys.v14827, maskMove13), (EN.Certificate.SharedKeys.v15071, maskMove14), (EN.Certificate.SharedKeys.v14832, maskMove28), (EN.Certificate.SharedKeys.v15074, maskMove98), (EN.Certificate.SharedKeys.v15242, maskMove15), (EN.Certificate.SharedKeys.v15404, maskMove16)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨223, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-120185) 33554432, #[(⟨5, 223, 4, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 223, 4, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 1781, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03027, maskMove0), (EN.Certificate.SharedKeys.v08890, maskMove29), (EN.Certificate.SharedKeys.v10181, maskMove19), (EN.Certificate.SharedKeys.v10477, maskMove5), (EN.Certificate.SharedKeys.v11424, maskMove6), (EN.Certificate.SharedKeys.v12677, maskMove26), (EN.Certificate.SharedKeys.v13322, maskMove20), (EN.Certificate.SharedKeys.v13665, maskMove7), (EN.Certificate.SharedKeys.v14245, maskMove8), (EN.Certificate.SharedKeys.v13620, maskMove30), (EN.Certificate.SharedKeys.v14636, maskMove99), (EN.Certificate.SharedKeys.v14827, maskMove13), (EN.Certificate.SharedKeys.v15071, maskMove14), (EN.Certificate.SharedKeys.v14832, maskMove28), (EN.Certificate.SharedKeys.v15074, maskMove98), (EN.Certificate.SharedKeys.v15242, maskMove15), (EN.Certificate.SharedKeys.v15404, maskMove16)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07392
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07408

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 4
  source := 763
  destination := 763
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 5
  source := 2555
  destination := 2555
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 3579
  destination := 3067
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 18939
  destination := 6907
  witness := ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 19963
  destination := 7159
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 133627
  destination := 6909
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 134651
  destination := 7165
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 150011
  destination := 39675
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 151035
  destination := 39927
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 526843
  destination := 39543
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 527867
  destination := 41967
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 543227
  destination := 43887
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 544251
  destination := 44015
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 657915
  destination := 43901
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 658939
  destination := 44027
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 674299
  destination := 48055
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 675323
  destination := 48119
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1051131
  destination := 42423
  witness := ⟨#[0, 1, 3, 4, 6, 2, 5], #[0, 1, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1052155
  destination := 42487
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1067515
  destination := 44471
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1068539
  destination := 44535
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1182203
  destination := 44475
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1183227
  destination := 44539
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1198587
  destination := 48567
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1199611
  destination := 48631
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1575419
  destination := 48695
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1576443
  destination := 48759
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1591803
  destination := 48823
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1592827
  destination := 48887
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1706491
  destination := 48827
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1707515
  destination := 48891
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1722875
  destination := 48893
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1723899
  destination := 48895
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 3547
  destination := 2927
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 19931
  destination := 7155
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 134619
  destination := 7157
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 151003
  destination := 39923
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 527835
  destination := 41959
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 544219
  destination := 44011
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 658907
  destination := 44025
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 675291
  destination := 48117
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1052123
  destination := 42235
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1068507
  destination := 44407
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1183195
  destination := 44537
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1199579
  destination := 48629
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1576411
  destination := 48758
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1592795
  destination := 48886
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1707483
  destination := 48890
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1723867
  destination := 48894
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 18907
  destination := 6891
  witness := ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 149979
  destination := 39667
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 543195
  destination := 43879
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 674267
  destination := 48053
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1067483
  destination := 44403
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1198555
  destination := 48565
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1591771
  destination := 48822
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1722843
  destination := 48892
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 133595
  destination := 6894
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 657883
  destination := 43894
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1182171
  destination := 44473
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1706459
  destination := 48826
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 526811
  destination := 39527
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1575387
  destination := 48694
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1051099
  destination := 42221
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 3
  source := 223
  destination := 223
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 943
  destination := 763
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 959
  destination := 959
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 2991
  destination := 1915
  witness := ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 3007
  destination := 1919
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 9135
  destination := 1917
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 9151
  destination := 2015
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 11183
  destination := 6011
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 11199
  destination := 6015
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 17327
  destination := 5943
  witness := ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 17343
  destination := 5951
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 19375
  destination := 6011
  witness := ⟨#[1, 2, 0, 5, 3, 4], #[2, 0, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 19391
  destination := 6015
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 25519
  destination := 7101
  witness := ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 25535
  destination := 7103
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 27567
  destination := 7166
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 27583
  destination := 7167
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 703
  destination := 703
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 2751
  destination := 959
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 8895
  destination := 1887
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 10943
  destination := 5951
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 17087
  destination := 1887
  witness := ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 19135
  destination := 2015
  witness := ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 25279
  destination := 7071
  witness := ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 27327
  destination := 7103
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 2735
  destination := 763
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 10927
  destination := 5943
  witness := ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 19119
  destination := 1917
  witness := ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 27311
  destination := 7101
  witness := ⟨#[1, 5, 0, 4, 2, 3], #[2, 0, 4, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 8879
  destination := 1781
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 25263
  destination := 6010
  witness := ⟨#[2, 4, 3, 1, 0, 5], #[4, 3, 0, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 17071
  destination := 1781
  witness := ⟨#[1, 3, 2, 4, 0, 5], #[4, 0, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 1198587
  destination := 48567
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 1199611
  destination := 48631
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 658907
  destination := 44025
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-79735) 16777216, #[(⟨6, 763, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06465, maskMove0), (EN.Certificate.SharedKeys.v16587, maskMove1), (EN.Certificate.SharedKeys.v17360, maskMove2), (EN.Certificate.SharedKeys.v18678, maskMove3), (EN.Certificate.SharedKeys.v19671, maskMove4), (EN.Certificate.SharedKeys.v18746, maskMove5), (EN.Certificate.SharedKeys.v19768, maskMove6), (EN.Certificate.SharedKeys.v23021, maskMove7), (EN.Certificate.SharedKeys.v23379, maskMove8), (EN.Certificate.SharedKeys.v22290, maskMove9), (EN.Certificate.SharedKeys.v24373, maskMove10), (EN.Certificate.SharedKeys.v25920, maskMove11), (EN.Certificate.SharedKeys.v26917, maskMove12), (EN.Certificate.SharedKeys.v26346, maskMove13), (EN.Certificate.SharedKeys.v27141, maskMove14), (EN.Certificate.SharedKeys.v30597, maskMove15), (EN.Certificate.SharedKeys.v31108, maskMove16), (EN.Certificate.SharedKeys.v25210, maskMove17), (EN.Certificate.SharedKeys.v25408, maskMove18), (EN.Certificate.SharedKeys.v28388, maskMove19), (EN.Certificate.SharedKeys.v29057, maskMove20), (EN.Certificate.SharedKeys.v28609, maskMove21), (EN.Certificate.SharedKeys.v29292, maskMove22), (EN.Certificate.SharedKeys.v31485, maskMove23), (EN.Certificate.SharedKeys.v31860, maskMove24), (EN.Certificate.SharedKeys.v32286, maskMove25), (EN.Certificate.SharedKeys.v32797, maskMove26), (EN.Certificate.SharedKeys.v33250, maskMove27), (EN.Certificate.SharedKeys.v33898, maskMove28), (EN.Certificate.SharedKeys.v33463, maskMove29), (EN.Certificate.SharedKeys.v33995, maskMove30), (EN.Certificate.SharedKeys.v34167, maskMove31), (EN.Certificate.SharedKeys.v34363, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-813981) 33554432, #[(⟨6, 763, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06464, maskMove0), (EN.Certificate.SharedKeys.v17004, maskMove33), (EN.Certificate.SharedKeys.v17360, maskMove2), (EN.Certificate.SharedKeys.v19474, maskMove34), (EN.Certificate.SharedKeys.v19671, maskMove4), (EN.Certificate.SharedKeys.v19560, maskMove35), (EN.Certificate.SharedKeys.v19768, maskMove6), (EN.Certificate.SharedKeys.v23289, maskMove36), (EN.Certificate.SharedKeys.v23379, maskMove8), (EN.Certificate.SharedKeys.v24243, maskMove37), (EN.Certificate.SharedKeys.v24373, maskMove10), (EN.Certificate.SharedKeys.v26663, maskMove38), (EN.Certificate.SharedKeys.v26917, maskMove12), (EN.Certificate.SharedKeys.v27021, maskMove39), (EN.Certificate.SharedKeys.v27141, maskMove14), (EN.Certificate.SharedKeys.v31029, maskMove40), (EN.Certificate.SharedKeys.v31108, maskMove16), (EN.Certificate.SharedKeys.v24971, maskMove41), (EN.Certificate.SharedKeys.v25408, maskMove18), (EN.Certificate.SharedKeys.v27913, maskMove42), (EN.Certificate.SharedKeys.v29057, maskMove20), (EN.Certificate.SharedKeys.v29148, maskMove43), (EN.Certificate.SharedKeys.v29292, maskMove22), (EN.Certificate.SharedKeys.v31781, maskMove44), (EN.Certificate.SharedKeys.v31860, maskMove24), (EN.Certificate.SharedKeys.v32719, maskMove45), (EN.Certificate.SharedKeys.v32797, maskMove26), (EN.Certificate.SharedKeys.v33843, maskMove46), (EN.Certificate.SharedKeys.v33898, maskMove28), (EN.Certificate.SharedKeys.v33944, maskMove47), (EN.Certificate.SharedKeys.v33995, maskMove30), (EN.Certificate.SharedKeys.v34258, maskMove48), (EN.Certificate.SharedKeys.v34363, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-922887) 67108864, #[(⟨6, 763, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6891, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06463, maskMove0), (EN.Certificate.SharedKeys.v18406, maskMove49), (EN.Certificate.SharedKeys.v18678, maskMove3), (EN.Certificate.SharedKeys.v19474, maskMove34), (EN.Certificate.SharedKeys.v19671, maskMove4), (EN.Certificate.SharedKeys.v22764, maskMove50), (EN.Certificate.SharedKeys.v23021, maskMove7), (EN.Certificate.SharedKeys.v23289, maskMove36), (EN.Certificate.SharedKeys.v23379, maskMove8), (EN.Certificate.SharedKeys.v25783, maskMove51), (EN.Certificate.SharedKeys.v25920, maskMove11), (EN.Certificate.SharedKeys.v26663, maskMove38), (EN.Certificate.SharedKeys.v26917, maskMove12), (EN.Certificate.SharedKeys.v30530, maskMove52), (EN.Certificate.SharedKeys.v30597, maskMove15), (EN.Certificate.SharedKeys.v31029, maskMove40), (EN.Certificate.SharedKeys.v31108, maskMove16), (EN.Certificate.SharedKeys.v27744, maskMove53), (EN.Certificate.SharedKeys.v28388, maskMove19), (EN.Certificate.SharedKeys.v27913, maskMove42), (EN.Certificate.SharedKeys.v29057, maskMove20), (EN.Certificate.SharedKeys.v31418, maskMove54), (EN.Certificate.SharedKeys.v31485, maskMove23), (EN.Certificate.SharedKeys.v31781, maskMove44), (EN.Certificate.SharedKeys.v31860, maskMove24), (EN.Certificate.SharedKeys.v33172, maskMove55), (EN.Certificate.SharedKeys.v33250, maskMove27), (EN.Certificate.SharedKeys.v33843, maskMove46), (EN.Certificate.SharedKeys.v33898, maskMove28), (EN.Certificate.SharedKeys.v34076, maskMove56), (EN.Certificate.SharedKeys.v34167, maskMove31), (EN.Certificate.SharedKeys.v34258, maskMove48), (EN.Certificate.SharedKeys.v34363, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-96387) 16777216, #[(⟨6, 763, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6894, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06462, maskMove0), (EN.Certificate.SharedKeys.v18521, maskMove57), (EN.Certificate.SharedKeys.v18746, maskMove5), (EN.Certificate.SharedKeys.v19560, maskMove35), (EN.Certificate.SharedKeys.v19768, maskMove6), (EN.Certificate.SharedKeys.v22764, maskMove50), (EN.Certificate.SharedKeys.v23021, maskMove7), (EN.Certificate.SharedKeys.v23289, maskMove36), (EN.Certificate.SharedKeys.v23379, maskMove8), (EN.Certificate.SharedKeys.v26180, maskMove58), (EN.Certificate.SharedKeys.v26346, maskMove13), (EN.Certificate.SharedKeys.v27021, maskMove39), (EN.Certificate.SharedKeys.v27141, maskMove14), (EN.Certificate.SharedKeys.v30530, maskMove52), (EN.Certificate.SharedKeys.v30597, maskMove15), (EN.Certificate.SharedKeys.v31029, maskMove40), (EN.Certificate.SharedKeys.v31108, maskMove16), (EN.Certificate.SharedKeys.v28488, maskMove59), (EN.Certificate.SharedKeys.v28609, maskMove21), (EN.Certificate.SharedKeys.v29148, maskMove43), (EN.Certificate.SharedKeys.v29292, maskMove22), (EN.Certificate.SharedKeys.v31418, maskMove54), (EN.Certificate.SharedKeys.v31485, maskMove23), (EN.Certificate.SharedKeys.v31781, maskMove44), (EN.Certificate.SharedKeys.v31860, maskMove24), (EN.Certificate.SharedKeys.v33385, maskMove60), (EN.Certificate.SharedKeys.v33463, maskMove29), (EN.Certificate.SharedKeys.v33944, maskMove47), (EN.Certificate.SharedKeys.v33995, maskMove30), (EN.Certificate.SharedKeys.v34076, maskMove56), (EN.Certificate.SharedKeys.v34167, maskMove31), (EN.Certificate.SharedKeys.v34258, maskMove48), (EN.Certificate.SharedKeys.v34363, maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-447807) 67108864, #[(⟨6, 763, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39527, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06461, maskMove0), (EN.Certificate.SharedKeys.v21875, maskMove61), (EN.Certificate.SharedKeys.v22290, maskMove9), (EN.Certificate.SharedKeys.v24243, maskMove37), (EN.Certificate.SharedKeys.v24373, maskMove10), (EN.Certificate.SharedKeys.v25783, maskMove51), (EN.Certificate.SharedKeys.v25920, maskMove11), (EN.Certificate.SharedKeys.v26663, maskMove38), (EN.Certificate.SharedKeys.v26917, maskMove12), (EN.Certificate.SharedKeys.v26180, maskMove58), (EN.Certificate.SharedKeys.v26346, maskMove13), (EN.Certificate.SharedKeys.v27021, maskMove39), (EN.Certificate.SharedKeys.v27141, maskMove14), (EN.Certificate.SharedKeys.v30530, maskMove52), (EN.Certificate.SharedKeys.v30597, maskMove15), (EN.Certificate.SharedKeys.v31029, maskMove40), (EN.Certificate.SharedKeys.v31108, maskMove16), (EN.Certificate.SharedKeys.v32220, maskMove62), (EN.Certificate.SharedKeys.v32286, maskMove25), (EN.Certificate.SharedKeys.v32719, maskMove45), (EN.Certificate.SharedKeys.v32797, maskMove26), (EN.Certificate.SharedKeys.v33172, maskMove55), (EN.Certificate.SharedKeys.v33250, maskMove27), (EN.Certificate.SharedKeys.v33843, maskMove46), (EN.Certificate.SharedKeys.v33898, maskMove28), (EN.Certificate.SharedKeys.v33385, maskMove60), (EN.Certificate.SharedKeys.v33463, maskMove29), (EN.Certificate.SharedKeys.v33944, maskMove47), (EN.Certificate.SharedKeys.v33995, maskMove30), (EN.Certificate.SharedKeys.v34076, maskMove56), (EN.Certificate.SharedKeys.v34167, maskMove31), (EN.Certificate.SharedKeys.v34258, maskMove48), (EN.Certificate.SharedKeys.v34363, maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-2208871) 67108864, #[(⟨6, 763, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42221, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06460, maskMove0), (EN.Certificate.SharedKeys.v24746, maskMove63), (EN.Certificate.SharedKeys.v25210, maskMove17), (EN.Certificate.SharedKeys.v24971, maskMove41), (EN.Certificate.SharedKeys.v25408, maskMove18), (EN.Certificate.SharedKeys.v27744, maskMove53), (EN.Certificate.SharedKeys.v28388, maskMove19), (EN.Certificate.SharedKeys.v27913, maskMove42), (EN.Certificate.SharedKeys.v29057, maskMove20), (EN.Certificate.SharedKeys.v28488, maskMove59), (EN.Certificate.SharedKeys.v28609, maskMove21), (EN.Certificate.SharedKeys.v29148, maskMove43), (EN.Certificate.SharedKeys.v29292, maskMove22), (EN.Certificate.SharedKeys.v31418, maskMove54), (EN.Certificate.SharedKeys.v31485, maskMove23), (EN.Certificate.SharedKeys.v31781, maskMove44), (EN.Certificate.SharedKeys.v31860, maskMove24), (EN.Certificate.SharedKeys.v32220, maskMove62), (EN.Certificate.SharedKeys.v32286, maskMove25), (EN.Certificate.SharedKeys.v32719, maskMove45), (EN.Certificate.SharedKeys.v32797, maskMove26), (EN.Certificate.SharedKeys.v33172, maskMove55), (EN.Certificate.SharedKeys.v33250, maskMove27), (EN.Certificate.SharedKeys.v33843, maskMove46), (EN.Certificate.SharedKeys.v33898, maskMove28), (EN.Certificate.SharedKeys.v33385, maskMove60), (EN.Certificate.SharedKeys.v33463, maskMove29), (EN.Certificate.SharedKeys.v33944, maskMove47), (EN.Certificate.SharedKeys.v33995, maskMove30), (EN.Certificate.SharedKeys.v34076, maskMove56), (EN.Certificate.SharedKeys.v34167, maskMove31), (EN.Certificate.SharedKeys.v34258, maskMove48), (EN.Certificate.SharedKeys.v34363, maskMove32)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨223, (1, 2), (1, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-120429) 16777216, #[(⟨5, 223, 4, 6, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 223, 4, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 9, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 9, 11, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03048, maskMove64), (EN.Certificate.SharedKeys.v06472, maskMove65), (EN.Certificate.SharedKeys.v08033, maskMove66), (EN.Certificate.SharedKeys.v10232, maskMove67), (EN.Certificate.SharedKeys.v10889, maskMove68), (EN.Certificate.SharedKeys.v10494, maskMove69), (EN.Certificate.SharedKeys.v11439, maskMove70), (EN.Certificate.SharedKeys.v13681, maskMove71), (EN.Certificate.SharedKeys.v14259, maskMove72), (EN.Certificate.SharedKeys.v12606, maskMove73), (EN.Certificate.SharedKeys.v13335, maskMove74), (EN.Certificate.SharedKeys.v13705, maskMove75), (EN.Certificate.SharedKeys.v14272, maskMove76), (EN.Certificate.SharedKeys.v14793, maskMove77), (EN.Certificate.SharedKeys.v15081, maskMove78), (EN.Certificate.SharedKeys.v15248, maskMove79), (EN.Certificate.SharedKeys.v15410, maskMove80)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨223, (1, 2), (1, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-786027) 33554432, #[(⟨5, 223, 4, 6, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 223, 4, 6, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 703, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 5, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7071, 7, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 9, 11, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03053, maskMove64), (EN.Certificate.SharedKeys.v05807, maskMove81), (EN.Certificate.SharedKeys.v08033, maskMove66), (EN.Certificate.SharedKeys.v08038, maskMove82), (EN.Certificate.SharedKeys.v10889, maskMove68), (EN.Certificate.SharedKeys.v10190, maskMove83), (EN.Certificate.SharedKeys.v11439, maskMove70), (EN.Certificate.SharedKeys.v13329, maskMove84), (EN.Certificate.SharedKeys.v14259, maskMove72), (EN.Certificate.SharedKeys.v10194, maskMove85), (EN.Certificate.SharedKeys.v13335, maskMove74), (EN.Certificate.SharedKeys.v11444, maskMove86), (EN.Certificate.SharedKeys.v14272, maskMove76), (EN.Certificate.SharedKeys.v14642, maskMove87), (EN.Certificate.SharedKeys.v15081, maskMove78), (EN.Certificate.SharedKeys.v15097, maskMove88), (EN.Certificate.SharedKeys.v15410, maskMove80)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨223, (1, 2), (1, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-1525847) 67108864, #[(⟨5, 223, 4, 6, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 223, 4, 6, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 763, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 5, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 9, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 9, 11, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03047, maskMove64), (EN.Certificate.SharedKeys.v06505, maskMove89), (EN.Certificate.SharedKeys.v08038, maskMove82), (EN.Certificate.SharedKeys.v10232, maskMove67), (EN.Certificate.SharedKeys.v10889, maskMove68), (EN.Certificate.SharedKeys.v12706, maskMove90), (EN.Certificate.SharedKeys.v13329, maskMove84), (EN.Certificate.SharedKeys.v13681, maskMove71), (EN.Certificate.SharedKeys.v14259, maskMove72), (EN.Certificate.SharedKeys.v10519, maskMove91), (EN.Certificate.SharedKeys.v11444, maskMove86), (EN.Certificate.SharedKeys.v13705, maskMove75), (EN.Certificate.SharedKeys.v14272, maskMove76), (EN.Certificate.SharedKeys.v14845, maskMove92), (EN.Certificate.SharedKeys.v15097, maskMove88), (EN.Certificate.SharedKeys.v15248, maskMove79), (EN.Certificate.SharedKeys.v15410, maskMove80)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨223, (1, 2), (1, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-2482619) 67108864, #[(⟨5, 223, 4, 6, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 223, 4, 6, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 1781, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 7, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 9, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 9, 11, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03046, maskMove64), (EN.Certificate.SharedKeys.v08898, maskMove93), (EN.Certificate.SharedKeys.v10190, maskMove83), (EN.Certificate.SharedKeys.v10494, maskMove69), (EN.Certificate.SharedKeys.v11439, maskMove70), (EN.Certificate.SharedKeys.v12706, maskMove90), (EN.Certificate.SharedKeys.v13329, maskMove84), (EN.Certificate.SharedKeys.v13681, maskMove71), (EN.Certificate.SharedKeys.v14259, maskMove72), (EN.Certificate.SharedKeys.v13561, maskMove94), (EN.Certificate.SharedKeys.v14642, maskMove87), (EN.Certificate.SharedKeys.v14793, maskMove77), (EN.Certificate.SharedKeys.v15081, maskMove78), (EN.Certificate.SharedKeys.v14845, maskMove92), (EN.Certificate.SharedKeys.v15097, maskMove88), (EN.Certificate.SharedKeys.v15248, maskMove79), (EN.Certificate.SharedKeys.v15410, maskMove80)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨223, (1, 2), (1, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-564243) 67108864, #[(⟨5, 223, 4, 6, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 223, 4, 6, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 1781, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 5, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 7, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 9, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 9, 11, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03045, maskMove64), (EN.Certificate.SharedKeys.v08750, maskMove95), (EN.Certificate.SharedKeys.v10194, maskMove85), (EN.Certificate.SharedKeys.v12606, maskMove73), (EN.Certificate.SharedKeys.v13335, maskMove74), (EN.Certificate.SharedKeys.v10519, maskMove91), (EN.Certificate.SharedKeys.v11444, maskMove86), (EN.Certificate.SharedKeys.v13705, maskMove75), (EN.Certificate.SharedKeys.v14272, maskMove76), (EN.Certificate.SharedKeys.v13561, maskMove94), (EN.Certificate.SharedKeys.v14642, maskMove87), (EN.Certificate.SharedKeys.v14793, maskMove77), (EN.Certificate.SharedKeys.v15081, maskMove78), (EN.Certificate.SharedKeys.v14845, maskMove92), (EN.Certificate.SharedKeys.v15097, maskMove88), (EN.Certificate.SharedKeys.v15248, maskMove79), (EN.Certificate.SharedKeys.v15410, maskMove80)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-58227) 8388608, #[(⟨6, 763, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06472, maskMove0), (EN.Certificate.SharedKeys.v16588, maskMove1), (EN.Certificate.SharedKeys.v17361, maskMove2), (EN.Certificate.SharedKeys.v18680, maskMove3), (EN.Certificate.SharedKeys.v19673, maskMove4), (EN.Certificate.SharedKeys.v18748, maskMove5), (EN.Certificate.SharedKeys.v19770, maskMove6), (EN.Certificate.SharedKeys.v23023, maskMove7), (EN.Certificate.SharedKeys.v23381, maskMove8), (EN.Certificate.SharedKeys.v22273, maskMove9), (EN.Certificate.SharedKeys.v24374, maskMove10), (EN.Certificate.SharedKeys.v25922, maskMove11), (EN.Certificate.SharedKeys.v26919, maskMove12), (EN.Certificate.SharedKeys.v26338, maskMove13), (EN.Certificate.SharedKeys.v27142, maskMove14), (EN.Certificate.SharedKeys.v30598, maskMove15), (EN.Certificate.SharedKeys.v31109, maskMove16), (EN.Certificate.SharedKeys.v25211, maskMove17), (EN.Certificate.SharedKeys.v25410, maskMove18), (EN.Certificate.SharedKeys.v28390, maskMove19), (EN.Certificate.SharedKeys.v29059, maskMove20), (EN.Certificate.SharedKeys.v28611, maskMove21), (EN.Certificate.SharedKeys.v29294, maskMove22), (EN.Certificate.SharedKeys.v31486, maskMove96), (EN.Certificate.SharedKeys.v31861, maskMove97), (EN.Certificate.SharedKeys.v32287, maskMove25), (EN.Certificate.SharedKeys.v32798, maskMove26), (EN.Certificate.SharedKeys.v33251, maskMove27), (EN.Certificate.SharedKeys.v33899, maskMove28), (EN.Certificate.SharedKeys.v33464, maskMove29), (EN.Certificate.SharedKeys.v33996, maskMove30), (EN.Certificate.SharedKeys.v34168, maskMove31), (EN.Certificate.SharedKeys.v34364, maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-143353) 4194304, #[(⟨6, 763, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06471, maskMove0), (EN.Certificate.SharedKeys.v17005, maskMove33), (EN.Certificate.SharedKeys.v17361, maskMove2), (EN.Certificate.SharedKeys.v19475, maskMove34), (EN.Certificate.SharedKeys.v19673, maskMove4), (EN.Certificate.SharedKeys.v19561, maskMove35), (EN.Certificate.SharedKeys.v19770, maskMove6), (EN.Certificate.SharedKeys.v23290, maskMove36), (EN.Certificate.SharedKeys.v23381, maskMove8), (EN.Certificate.SharedKeys.v24244, maskMove37), (EN.Certificate.SharedKeys.v24374, maskMove10), (EN.Certificate.SharedKeys.v26664, maskMove38), (EN.Certificate.SharedKeys.v26919, maskMove12), (EN.Certificate.SharedKeys.v27022, maskMove98), (EN.Certificate.SharedKeys.v27142, maskMove14), (EN.Certificate.SharedKeys.v31030, maskMove40), (EN.Certificate.SharedKeys.v31109, maskMove16), (EN.Certificate.SharedKeys.v24973, maskMove41), (EN.Certificate.SharedKeys.v25410, maskMove18), (EN.Certificate.SharedKeys.v27915, maskMove42), (EN.Certificate.SharedKeys.v29059, maskMove20), (EN.Certificate.SharedKeys.v29150, maskMove43), (EN.Certificate.SharedKeys.v29294, maskMove22), (EN.Certificate.SharedKeys.v31783, maskMove44), (EN.Certificate.SharedKeys.v31861, maskMove97), (EN.Certificate.SharedKeys.v32720, maskMove45), (EN.Certificate.SharedKeys.v32798, maskMove26), (EN.Certificate.SharedKeys.v33844, maskMove46), (EN.Certificate.SharedKeys.v33899, maskMove28), (EN.Certificate.SharedKeys.v33945, maskMove47), (EN.Certificate.SharedKeys.v33996, maskMove30), (EN.Certificate.SharedKeys.v34259, maskMove48), (EN.Certificate.SharedKeys.v34364, maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-1281101) 67108864, #[(⟨6, 763, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6891, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06470, maskMove0), (EN.Certificate.SharedKeys.v18408, maskMove49), (EN.Certificate.SharedKeys.v18680, maskMove3), (EN.Certificate.SharedKeys.v19475, maskMove34), (EN.Certificate.SharedKeys.v19673, maskMove4), (EN.Certificate.SharedKeys.v22765, maskMove50), (EN.Certificate.SharedKeys.v23023, maskMove7), (EN.Certificate.SharedKeys.v23290, maskMove36), (EN.Certificate.SharedKeys.v23381, maskMove8), (EN.Certificate.SharedKeys.v25785, maskMove51), (EN.Certificate.SharedKeys.v25922, maskMove11), (EN.Certificate.SharedKeys.v26664, maskMove38), (EN.Certificate.SharedKeys.v26919, maskMove12), (EN.Certificate.SharedKeys.v30531, maskMove52), (EN.Certificate.SharedKeys.v30598, maskMove15), (EN.Certificate.SharedKeys.v31030, maskMove40), (EN.Certificate.SharedKeys.v31109, maskMove16), (EN.Certificate.SharedKeys.v27746, maskMove53), (EN.Certificate.SharedKeys.v28390, maskMove19), (EN.Certificate.SharedKeys.v27915, maskMove42), (EN.Certificate.SharedKeys.v29059, maskMove20), (EN.Certificate.SharedKeys.v31420, maskMove54), (EN.Certificate.SharedKeys.v31486, maskMove96), (EN.Certificate.SharedKeys.v31783, maskMove44), (EN.Certificate.SharedKeys.v31861, maskMove97), (EN.Certificate.SharedKeys.v33173, maskMove55), (EN.Certificate.SharedKeys.v33251, maskMove27), (EN.Certificate.SharedKeys.v33844, maskMove46), (EN.Certificate.SharedKeys.v33899, maskMove28), (EN.Certificate.SharedKeys.v34077, maskMove56), (EN.Certificate.SharedKeys.v34168, maskMove31), (EN.Certificate.SharedKeys.v34259, maskMove48), (EN.Certificate.SharedKeys.v34364, maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (147711) 33554432, #[(⟨6, 763, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6894, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06469, maskMove0), (EN.Certificate.SharedKeys.v18522, maskMove57), (EN.Certificate.SharedKeys.v18748, maskMove5), (EN.Certificate.SharedKeys.v19561, maskMove35), (EN.Certificate.SharedKeys.v19770, maskMove6), (EN.Certificate.SharedKeys.v22765, maskMove50), (EN.Certificate.SharedKeys.v23023, maskMove7), (EN.Certificate.SharedKeys.v23290, maskMove36), (EN.Certificate.SharedKeys.v23381, maskMove8), (EN.Certificate.SharedKeys.v26172, maskMove58), (EN.Certificate.SharedKeys.v26338, maskMove13), (EN.Certificate.SharedKeys.v27022, maskMove98), (EN.Certificate.SharedKeys.v27142, maskMove14), (EN.Certificate.SharedKeys.v30531, maskMove52), (EN.Certificate.SharedKeys.v30598, maskMove15), (EN.Certificate.SharedKeys.v31030, maskMove40), (EN.Certificate.SharedKeys.v31109, maskMove16), (EN.Certificate.SharedKeys.v28490, maskMove59), (EN.Certificate.SharedKeys.v28611, maskMove21), (EN.Certificate.SharedKeys.v29150, maskMove43), (EN.Certificate.SharedKeys.v29294, maskMove22), (EN.Certificate.SharedKeys.v31420, maskMove54), (EN.Certificate.SharedKeys.v31486, maskMove96), (EN.Certificate.SharedKeys.v31783, maskMove44), (EN.Certificate.SharedKeys.v31861, maskMove97), (EN.Certificate.SharedKeys.v33386, maskMove60), (EN.Certificate.SharedKeys.v33464, maskMove29), (EN.Certificate.SharedKeys.v33945, maskMove47), (EN.Certificate.SharedKeys.v33996, maskMove30), (EN.Certificate.SharedKeys.v34077, maskMove56), (EN.Certificate.SharedKeys.v34168, maskMove31), (EN.Certificate.SharedKeys.v34259, maskMove48), (EN.Certificate.SharedKeys.v34364, maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-118629) 8388608, #[(⟨6, 763, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39527, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06468, maskMove0), (EN.Certificate.SharedKeys.v21860, maskMove61), (EN.Certificate.SharedKeys.v22273, maskMove9), (EN.Certificate.SharedKeys.v24244, maskMove37), (EN.Certificate.SharedKeys.v24374, maskMove10), (EN.Certificate.SharedKeys.v25785, maskMove51), (EN.Certificate.SharedKeys.v25922, maskMove11), (EN.Certificate.SharedKeys.v26664, maskMove38), (EN.Certificate.SharedKeys.v26919, maskMove12), (EN.Certificate.SharedKeys.v26172, maskMove58), (EN.Certificate.SharedKeys.v26338, maskMove13), (EN.Certificate.SharedKeys.v27022, maskMove98), (EN.Certificate.SharedKeys.v27142, maskMove14), (EN.Certificate.SharedKeys.v30531, maskMove52), (EN.Certificate.SharedKeys.v30598, maskMove15), (EN.Certificate.SharedKeys.v31030, maskMove40), (EN.Certificate.SharedKeys.v31109, maskMove16), (EN.Certificate.SharedKeys.v32221, maskMove62), (EN.Certificate.SharedKeys.v32287, maskMove25), (EN.Certificate.SharedKeys.v32720, maskMove45), (EN.Certificate.SharedKeys.v32798, maskMove26), (EN.Certificate.SharedKeys.v33173, maskMove55), (EN.Certificate.SharedKeys.v33251, maskMove27), (EN.Certificate.SharedKeys.v33844, maskMove46), (EN.Certificate.SharedKeys.v33899, maskMove28), (EN.Certificate.SharedKeys.v33386, maskMove60), (EN.Certificate.SharedKeys.v33464, maskMove29), (EN.Certificate.SharedKeys.v33945, maskMove47), (EN.Certificate.SharedKeys.v33996, maskMove30), (EN.Certificate.SharedKeys.v34077, maskMove56), (EN.Certificate.SharedKeys.v34168, maskMove31), (EN.Certificate.SharedKeys.v34259, maskMove48), (EN.Certificate.SharedKeys.v34364, maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07408
end
