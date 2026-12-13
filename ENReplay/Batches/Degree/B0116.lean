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
namespace EN.Certificate.ReplayDegreeRows.Rows07424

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
  source := 1051099
  destination := 42221
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 1051131
  destination := 42423
  witness := ⟨#[0, 1, 3, 4, 6, 2, 5], #[0, 1, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 1052123
  destination := 42235
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 1052155
  destination := 42487
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 1067483
  destination := 44403
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 1067515
  destination := 44471
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 1068507
  destination := 44407
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 1068539
  destination := 44535
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 1182171
  destination := 44473
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 1182203
  destination := 44475
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 1183195
  destination := 44537
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 1183227
  destination := 44539
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 1198555
  destination := 48565
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 1198587
  destination := 48567
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 1199579
  destination := 48629
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 1199611
  destination := 48631
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1575387
  destination := 48694
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1575419
  destination := 48695
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1576411
  destination := 48758
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1576443
  destination := 48759
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1591771
  destination := 48822
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1591803
  destination := 48823
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1592795
  destination := 48886
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1592827
  destination := 48887
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1706459
  destination := 48826
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1706491
  destination := 48827
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1707483
  destination := 48890
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1707515
  destination := 48891
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1722843
  destination := 48892
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1722875
  destination := 48893
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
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
  witness := ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩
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
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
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
  source := 1198587
  destination := 48567
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1199611
  destination := 48631
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 3547
  destination := 2927
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 19931
  destination := 7155
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 134619
  destination := 7157
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 151003
  destination := 39923
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 527835
  destination := 41959
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 544219
  destination := 44011
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 658907
  destination := 44025
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 675291
  destination := 48117
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 18907
  destination := 6891
  witness := ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 149979
  destination := 39667
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 543195
  destination := 43879
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 674267
  destination := 48053
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 133595
  destination := 6894
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 657883
  destination := 43894
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 526811
  destination := 39527
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 3
  source := 223
  destination := 223
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 2735
  destination := 763
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 2751
  destination := 959
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 2991
  destination := 1915
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 3007
  destination := 1919
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 10927
  destination := 5943
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 10943
  destination := 5951
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 11183
  destination := 6011
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 11199
  destination := 6015
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 19119
  destination := 1917
  witness := ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 19135
  destination := 2015
  witness := ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 19375
  destination := 6011
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 19391
  destination := 6015
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 27311
  destination := 7101
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 27327
  destination := 7103
  witness := ⟨#[0, 3, 2, 5, 4, 1], #[0, 5, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 27567
  destination := 7166
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 27583
  destination := 7167
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 703
  destination := 703
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 959
  destination := 959
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 8895
  destination := 1887
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 9151
  destination := 2015
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 17087
  destination := 1887
  witness := ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 17343
  destination := 5951
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 25279
  destination := 7071
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 25535
  destination := 7103
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 943
  destination := 763
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 9135
  destination := 1917
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 17327
  destination := 5943
  witness := ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 25519
  destination := 7101
  witness := ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩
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
  level := 4
  source := 25263
  destination := 6010
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 8879
  destination := 1781
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 1052155
  destination := 42487
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 1068539
  destination := 44535
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 18907
  destination := 6891
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 5
  source := 1067483
  destination := 44403
  witness := ⟨#[2, 0, 1, 6, 5, 3, 4], #[1, 2, 0, 5, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-123311) 4194304, #[(⟨6, 763, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42221, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06467, maskMove0), (EN.Certificate.SharedKeys.v24747, maskMove1), (EN.Certificate.SharedKeys.v25211, maskMove2), (EN.Certificate.SharedKeys.v24973, maskMove3), (EN.Certificate.SharedKeys.v25410, maskMove4), (EN.Certificate.SharedKeys.v27746, maskMove5), (EN.Certificate.SharedKeys.v28390, maskMove6), (EN.Certificate.SharedKeys.v27915, maskMove7), (EN.Certificate.SharedKeys.v29059, maskMove8), (EN.Certificate.SharedKeys.v28490, maskMove9), (EN.Certificate.SharedKeys.v28611, maskMove10), (EN.Certificate.SharedKeys.v29150, maskMove11), (EN.Certificate.SharedKeys.v29294, maskMove12), (EN.Certificate.SharedKeys.v31420, maskMove13), (EN.Certificate.SharedKeys.v31486, maskMove14), (EN.Certificate.SharedKeys.v31783, maskMove15), (EN.Certificate.SharedKeys.v31861, maskMove16), (EN.Certificate.SharedKeys.v32221, maskMove17), (EN.Certificate.SharedKeys.v32287, maskMove18), (EN.Certificate.SharedKeys.v32720, maskMove19), (EN.Certificate.SharedKeys.v32798, maskMove20), (EN.Certificate.SharedKeys.v33173, maskMove21), (EN.Certificate.SharedKeys.v33251, maskMove22), (EN.Certificate.SharedKeys.v33844, maskMove23), (EN.Certificate.SharedKeys.v33899, maskMove24), (EN.Certificate.SharedKeys.v33386, maskMove25), (EN.Certificate.SharedKeys.v33464, maskMove26), (EN.Certificate.SharedKeys.v33945, maskMove27), (EN.Certificate.SharedKeys.v33996, maskMove28), (EN.Certificate.SharedKeys.v34077, maskMove29), (EN.Certificate.SharedKeys.v34168, maskMove30), (EN.Certificate.SharedKeys.v34259, maskMove31), (EN.Certificate.SharedKeys.v34364, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-458199) 33554432, #[(⟨6, 763, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06479, maskMove0), (EN.Certificate.SharedKeys.v16589, maskMove33), (EN.Certificate.SharedKeys.v17362, maskMove34), (EN.Certificate.SharedKeys.v18682, maskMove35), (EN.Certificate.SharedKeys.v19674, maskMove36), (EN.Certificate.SharedKeys.v18749, maskMove37), (EN.Certificate.SharedKeys.v19771, maskMove38), (EN.Certificate.SharedKeys.v23024, maskMove39), (EN.Certificate.SharedKeys.v23382, maskMove40), (EN.Certificate.SharedKeys.v22292, maskMove41), (EN.Certificate.SharedKeys.v24375, maskMove42), (EN.Certificate.SharedKeys.v25924, maskMove43), (EN.Certificate.SharedKeys.v26920, maskMove44), (EN.Certificate.SharedKeys.v26347, maskMove45), (EN.Certificate.SharedKeys.v27143, maskMove46), (EN.Certificate.SharedKeys.v30599, maskMove47), (EN.Certificate.SharedKeys.v31110, maskMove48), (EN.Certificate.SharedKeys.v25202, maskMove2), (EN.Certificate.SharedKeys.v25409, maskMove4), (EN.Certificate.SharedKeys.v28389, maskMove6), (EN.Certificate.SharedKeys.v29058, maskMove8), (EN.Certificate.SharedKeys.v28610, maskMove10), (EN.Certificate.SharedKeys.v29293, maskMove12), (EN.Certificate.SharedKeys.v31486, maskMove49), (EN.Certificate.SharedKeys.v31861, maskMove50), (EN.Certificate.SharedKeys.v32288, maskMove18), (EN.Certificate.SharedKeys.v32799, maskMove20), (EN.Certificate.SharedKeys.v33252, maskMove22), (EN.Certificate.SharedKeys.v33900, maskMove24), (EN.Certificate.SharedKeys.v33465, maskMove26), (EN.Certificate.SharedKeys.v33997, maskMove28), (EN.Certificate.SharedKeys.v34169, maskMove30), (EN.Certificate.SharedKeys.v34365, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-746511) 33554432, #[(⟨6, 763, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06478, maskMove0), (EN.Certificate.SharedKeys.v17006, maskMove51), (EN.Certificate.SharedKeys.v17362, maskMove34), (EN.Certificate.SharedKeys.v19476, maskMove52), (EN.Certificate.SharedKeys.v19674, maskMove36), (EN.Certificate.SharedKeys.v19562, maskMove53), (EN.Certificate.SharedKeys.v19771, maskMove38), (EN.Certificate.SharedKeys.v23291, maskMove54), (EN.Certificate.SharedKeys.v23382, maskMove40), (EN.Certificate.SharedKeys.v24245, maskMove55), (EN.Certificate.SharedKeys.v24375, maskMove42), (EN.Certificate.SharedKeys.v26665, maskMove56), (EN.Certificate.SharedKeys.v26920, maskMove44), (EN.Certificate.SharedKeys.v27023, maskMove57), (EN.Certificate.SharedKeys.v27143, maskMove46), (EN.Certificate.SharedKeys.v31031, maskMove58), (EN.Certificate.SharedKeys.v31110, maskMove48), (EN.Certificate.SharedKeys.v24972, maskMove3), (EN.Certificate.SharedKeys.v25409, maskMove4), (EN.Certificate.SharedKeys.v27914, maskMove7), (EN.Certificate.SharedKeys.v29058, maskMove8), (EN.Certificate.SharedKeys.v29149, maskMove11), (EN.Certificate.SharedKeys.v29293, maskMove12), (EN.Certificate.SharedKeys.v31782, maskMove15), (EN.Certificate.SharedKeys.v31861, maskMove50), (EN.Certificate.SharedKeys.v32721, maskMove19), (EN.Certificate.SharedKeys.v32799, maskMove20), (EN.Certificate.SharedKeys.v33845, maskMove23), (EN.Certificate.SharedKeys.v33900, maskMove24), (EN.Certificate.SharedKeys.v33946, maskMove27), (EN.Certificate.SharedKeys.v33997, maskMove28), (EN.Certificate.SharedKeys.v34260, maskMove31), (EN.Certificate.SharedKeys.v34365, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-1358709) 67108864, #[(⟨6, 763, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6891, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06477, maskMove0), (EN.Certificate.SharedKeys.v18409, maskMove59), (EN.Certificate.SharedKeys.v18682, maskMove35), (EN.Certificate.SharedKeys.v19476, maskMove52), (EN.Certificate.SharedKeys.v19674, maskMove36), (EN.Certificate.SharedKeys.v22766, maskMove60), (EN.Certificate.SharedKeys.v23024, maskMove39), (EN.Certificate.SharedKeys.v23291, maskMove54), (EN.Certificate.SharedKeys.v23382, maskMove40), (EN.Certificate.SharedKeys.v25786, maskMove61), (EN.Certificate.SharedKeys.v25924, maskMove43), (EN.Certificate.SharedKeys.v26665, maskMove56), (EN.Certificate.SharedKeys.v26920, maskMove44), (EN.Certificate.SharedKeys.v30532, maskMove62), (EN.Certificate.SharedKeys.v30599, maskMove47), (EN.Certificate.SharedKeys.v31031, maskMove58), (EN.Certificate.SharedKeys.v31110, maskMove48), (EN.Certificate.SharedKeys.v27745, maskMove5), (EN.Certificate.SharedKeys.v28389, maskMove6), (EN.Certificate.SharedKeys.v27914, maskMove7), (EN.Certificate.SharedKeys.v29058, maskMove8), (EN.Certificate.SharedKeys.v31419, maskMove13), (EN.Certificate.SharedKeys.v31486, maskMove49), (EN.Certificate.SharedKeys.v31782, maskMove15), (EN.Certificate.SharedKeys.v31861, maskMove50), (EN.Certificate.SharedKeys.v33174, maskMove21), (EN.Certificate.SharedKeys.v33252, maskMove22), (EN.Certificate.SharedKeys.v33845, maskMove23), (EN.Certificate.SharedKeys.v33900, maskMove24), (EN.Certificate.SharedKeys.v34078, maskMove29), (EN.Certificate.SharedKeys.v34169, maskMove30), (EN.Certificate.SharedKeys.v34260, maskMove31), (EN.Certificate.SharedKeys.v34365, maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-755223) 67108864, #[(⟨6, 763, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6894, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06476, maskMove0), (EN.Certificate.SharedKeys.v18523, maskMove63), (EN.Certificate.SharedKeys.v18749, maskMove37), (EN.Certificate.SharedKeys.v19562, maskMove53), (EN.Certificate.SharedKeys.v19771, maskMove38), (EN.Certificate.SharedKeys.v22766, maskMove60), (EN.Certificate.SharedKeys.v23024, maskMove39), (EN.Certificate.SharedKeys.v23291, maskMove54), (EN.Certificate.SharedKeys.v23382, maskMove40), (EN.Certificate.SharedKeys.v26181, maskMove64), (EN.Certificate.SharedKeys.v26347, maskMove45), (EN.Certificate.SharedKeys.v27023, maskMove57), (EN.Certificate.SharedKeys.v27143, maskMove46), (EN.Certificate.SharedKeys.v30532, maskMove62), (EN.Certificate.SharedKeys.v30599, maskMove47), (EN.Certificate.SharedKeys.v31031, maskMove58), (EN.Certificate.SharedKeys.v31110, maskMove48), (EN.Certificate.SharedKeys.v28489, maskMove9), (EN.Certificate.SharedKeys.v28610, maskMove10), (EN.Certificate.SharedKeys.v29149, maskMove11), (EN.Certificate.SharedKeys.v29293, maskMove12), (EN.Certificate.SharedKeys.v31419, maskMove13), (EN.Certificate.SharedKeys.v31486, maskMove49), (EN.Certificate.SharedKeys.v31782, maskMove15), (EN.Certificate.SharedKeys.v31861, maskMove50), (EN.Certificate.SharedKeys.v33387, maskMove25), (EN.Certificate.SharedKeys.v33465, maskMove26), (EN.Certificate.SharedKeys.v33946, maskMove27), (EN.Certificate.SharedKeys.v33997, maskMove28), (EN.Certificate.SharedKeys.v34078, maskMove29), (EN.Certificate.SharedKeys.v34169, maskMove30), (EN.Certificate.SharedKeys.v34260, maskMove31), (EN.Certificate.SharedKeys.v34365, maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-1454423) 33554432, #[(⟨6, 763, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39527, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06475, maskMove0), (EN.Certificate.SharedKeys.v21876, maskMove65), (EN.Certificate.SharedKeys.v22292, maskMove41), (EN.Certificate.SharedKeys.v24245, maskMove55), (EN.Certificate.SharedKeys.v24375, maskMove42), (EN.Certificate.SharedKeys.v25786, maskMove61), (EN.Certificate.SharedKeys.v25924, maskMove43), (EN.Certificate.SharedKeys.v26665, maskMove56), (EN.Certificate.SharedKeys.v26920, maskMove44), (EN.Certificate.SharedKeys.v26181, maskMove64), (EN.Certificate.SharedKeys.v26347, maskMove45), (EN.Certificate.SharedKeys.v27023, maskMove57), (EN.Certificate.SharedKeys.v27143, maskMove46), (EN.Certificate.SharedKeys.v30532, maskMove62), (EN.Certificate.SharedKeys.v30599, maskMove47), (EN.Certificate.SharedKeys.v31031, maskMove58), (EN.Certificate.SharedKeys.v31110, maskMove48), (EN.Certificate.SharedKeys.v32222, maskMove17), (EN.Certificate.SharedKeys.v32288, maskMove18), (EN.Certificate.SharedKeys.v32721, maskMove19), (EN.Certificate.SharedKeys.v32799, maskMove20), (EN.Certificate.SharedKeys.v33174, maskMove21), (EN.Certificate.SharedKeys.v33252, maskMove22), (EN.Certificate.SharedKeys.v33845, maskMove23), (EN.Certificate.SharedKeys.v33900, maskMove24), (EN.Certificate.SharedKeys.v33387, maskMove25), (EN.Certificate.SharedKeys.v33465, maskMove26), (EN.Certificate.SharedKeys.v33946, maskMove27), (EN.Certificate.SharedKeys.v33997, maskMove28), (EN.Certificate.SharedKeys.v34078, maskMove29), (EN.Certificate.SharedKeys.v34169, maskMove30), (EN.Certificate.SharedKeys.v34260, maskMove31), (EN.Certificate.SharedKeys.v34365, maskMove32)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 2), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-230843) 67108864, #[(⟨6, 763, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42221, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06474, maskMove0), (EN.Certificate.SharedKeys.v24742, maskMove1), (EN.Certificate.SharedKeys.v25202, maskMove2), (EN.Certificate.SharedKeys.v24972, maskMove3), (EN.Certificate.SharedKeys.v25409, maskMove4), (EN.Certificate.SharedKeys.v27745, maskMove5), (EN.Certificate.SharedKeys.v28389, maskMove6), (EN.Certificate.SharedKeys.v27914, maskMove7), (EN.Certificate.SharedKeys.v29058, maskMove8), (EN.Certificate.SharedKeys.v28489, maskMove9), (EN.Certificate.SharedKeys.v28610, maskMove10), (EN.Certificate.SharedKeys.v29149, maskMove11), (EN.Certificate.SharedKeys.v29293, maskMove12), (EN.Certificate.SharedKeys.v31419, maskMove13), (EN.Certificate.SharedKeys.v31486, maskMove49), (EN.Certificate.SharedKeys.v31782, maskMove15), (EN.Certificate.SharedKeys.v31861, maskMove50), (EN.Certificate.SharedKeys.v32222, maskMove17), (EN.Certificate.SharedKeys.v32288, maskMove18), (EN.Certificate.SharedKeys.v32721, maskMove19), (EN.Certificate.SharedKeys.v32799, maskMove20), (EN.Certificate.SharedKeys.v33174, maskMove21), (EN.Certificate.SharedKeys.v33252, maskMove22), (EN.Certificate.SharedKeys.v33845, maskMove23), (EN.Certificate.SharedKeys.v33900, maskMove24), (EN.Certificate.SharedKeys.v33387, maskMove25), (EN.Certificate.SharedKeys.v33465, maskMove26), (EN.Certificate.SharedKeys.v33946, maskMove27), (EN.Certificate.SharedKeys.v33997, maskMove28), (EN.Certificate.SharedKeys.v34078, maskMove29), (EN.Certificate.SharedKeys.v34169, maskMove30), (EN.Certificate.SharedKeys.v34260, maskMove31), (EN.Certificate.SharedKeys.v34365, maskMove32)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-703465) 67108864, #[(⟨5, 223, 0, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 223, 0, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 763, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7166, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02870, maskMove66), (EN.Certificate.SharedKeys.v06486, maskMove67), (EN.Certificate.SharedKeys.v07934, maskMove68), (EN.Certificate.SharedKeys.v10224, maskMove69), (EN.Certificate.SharedKeys.v10763, maskMove70), (EN.Certificate.SharedKeys.v12618, maskMove71), (EN.Certificate.SharedKeys.v13167, maskMove72), (EN.Certificate.SharedKeys.v13632, maskMove73), (EN.Certificate.SharedKeys.v14080, maskMove74), (EN.Certificate.SharedKeys.v10508, maskMove75), (EN.Certificate.SharedKeys.v11365, maskMove76), (EN.Certificate.SharedKeys.v13686, maskMove77), (EN.Certificate.SharedKeys.v14134, maskMove78), (EN.Certificate.SharedKeys.v14799, maskMove79), (EN.Certificate.SharedKeys.v14999, maskMove80), (EN.Certificate.SharedKeys.v15179, maskMove81), (EN.Certificate.SharedKeys.v15341, maskMove82)]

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
  replayPatternAt 3 ⟨223, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-194847) 33554432, #[(⟨5, 223, 0, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 223, 0, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02879, maskMove66), (EN.Certificate.SharedKeys.v05723, maskMove83), (EN.Certificate.SharedKeys.v07895, maskMove84), (EN.Certificate.SharedKeys.v07934, maskMove68), (EN.Certificate.SharedKeys.v10763, maskMove70), (EN.Certificate.SharedKeys.v10087, maskMove85), (EN.Certificate.SharedKeys.v11284, maskMove86), (EN.Certificate.SharedKeys.v13167, maskMove72), (EN.Certificate.SharedKeys.v14080, maskMove74), (EN.Certificate.SharedKeys.v10129, maskMove87), (EN.Certificate.SharedKeys.v13212, maskMove88), (EN.Certificate.SharedKeys.v11365, maskMove76), (EN.Certificate.SharedKeys.v14134, maskMove78), (EN.Certificate.SharedKeys.v14617, maskMove89), (EN.Certificate.SharedKeys.v14922, maskMove90), (EN.Certificate.SharedKeys.v14999, maskMove80), (EN.Certificate.SharedKeys.v15341, maskMove82)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-1581) 524288, #[(⟨5, 223, 0, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 223, 0, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 763, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02874, maskMove66), (EN.Certificate.SharedKeys.v06414, maskMove91), (EN.Certificate.SharedKeys.v07895, maskMove84), (EN.Certificate.SharedKeys.v10224, maskMove69), (EN.Certificate.SharedKeys.v10763, maskMove70), (EN.Certificate.SharedKeys.v10421, maskMove92), (EN.Certificate.SharedKeys.v11284, maskMove86), (EN.Certificate.SharedKeys.v13632, maskMove73), (EN.Certificate.SharedKeys.v14080, maskMove74), (EN.Certificate.SharedKeys.v12653, maskMove93), (EN.Certificate.SharedKeys.v13212, maskMove88), (EN.Certificate.SharedKeys.v13686, maskMove77), (EN.Certificate.SharedKeys.v14134, maskMove78), (EN.Certificate.SharedKeys.v14703, maskMove94), (EN.Certificate.SharedKeys.v14922, maskMove90), (EN.Certificate.SharedKeys.v15179, maskMove81), (EN.Certificate.SharedKeys.v15341, maskMove82)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-710181) 67108864, #[(⟨5, 223, 0, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 223, 0, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1781, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 2, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02868, maskMove66), (EN.Certificate.SharedKeys.v08856, maskMove95), (EN.Certificate.SharedKeys.v10129, maskMove87), (EN.Certificate.SharedKeys.v12653, maskMove93), (EN.Certificate.SharedKeys.v13212, maskMove88), (EN.Certificate.SharedKeys.v10508, maskMove75), (EN.Certificate.SharedKeys.v11365, maskMove76), (EN.Certificate.SharedKeys.v13686, maskMove77), (EN.Certificate.SharedKeys.v14134, maskMove78), (EN.Certificate.SharedKeys.v13613, maskMove96), (EN.Certificate.SharedKeys.v14617, maskMove89), (EN.Certificate.SharedKeys.v14703, maskMove94), (EN.Certificate.SharedKeys.v14922, maskMove90), (EN.Certificate.SharedKeys.v14799, maskMove79), (EN.Certificate.SharedKeys.v14999, maskMove80), (EN.Certificate.SharedKeys.v15179, maskMove81), (EN.Certificate.SharedKeys.v15341, maskMove82)]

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
  replayPatternAt 3 ⟨223, (0, 1), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-527743) 67108864, #[(⟨5, 223, 0, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 223, 0, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 1781, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 0, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 9, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02869, maskMove66), (EN.Certificate.SharedKeys.v08827, maskMove97), (EN.Certificate.SharedKeys.v10087, maskMove85), (EN.Certificate.SharedKeys.v10421, maskMove92), (EN.Certificate.SharedKeys.v11284, maskMove86), (EN.Certificate.SharedKeys.v12618, maskMove71), (EN.Certificate.SharedKeys.v13167, maskMove72), (EN.Certificate.SharedKeys.v13632, maskMove73), (EN.Certificate.SharedKeys.v14080, maskMove74), (EN.Certificate.SharedKeys.v13613, maskMove96), (EN.Certificate.SharedKeys.v14617, maskMove89), (EN.Certificate.SharedKeys.v14703, maskMove94), (EN.Certificate.SharedKeys.v14922, maskMove90), (EN.Certificate.SharedKeys.v14799, maskMove79), (EN.Certificate.SharedKeys.v14999, maskMove80), (EN.Certificate.SharedKeys.v15179, maskMove81), (EN.Certificate.SharedKeys.v15341, maskMove82)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-103401) 33554432, #[(⟨6, 763, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06486, maskMove0), (EN.Certificate.SharedKeys.v16590, maskMove33), (EN.Certificate.SharedKeys.v17363, maskMove34), (EN.Certificate.SharedKeys.v18683, maskMove35), (EN.Certificate.SharedKeys.v19675, maskMove36), (EN.Certificate.SharedKeys.v18751, maskMove37), (EN.Certificate.SharedKeys.v19773, maskMove38), (EN.Certificate.SharedKeys.v23025, maskMove39), (EN.Certificate.SharedKeys.v23383, maskMove40), (EN.Certificate.SharedKeys.v22295, maskMove41), (EN.Certificate.SharedKeys.v24376, maskMove42), (EN.Certificate.SharedKeys.v25925, maskMove43), (EN.Certificate.SharedKeys.v26921, maskMove44), (EN.Certificate.SharedKeys.v26350, maskMove45), (EN.Certificate.SharedKeys.v27146, maskMove46), (EN.Certificate.SharedKeys.v30600, maskMove47), (EN.Certificate.SharedKeys.v31112, maskMove48), (EN.Certificate.SharedKeys.v25212, maskMove2), (EN.Certificate.SharedKeys.v25402, maskMove98), (EN.Certificate.SharedKeys.v28391, maskMove6), (EN.Certificate.SharedKeys.v29050, maskMove99), (EN.Certificate.SharedKeys.v28613, maskMove10), (EN.Certificate.SharedKeys.v29297, maskMove12), (EN.Certificate.SharedKeys.v31487, maskMove49), (EN.Certificate.SharedKeys.v31863, maskMove50), (EN.Certificate.SharedKeys.v32291, maskMove18), (EN.Certificate.SharedKeys.v32803, maskMove20), (EN.Certificate.SharedKeys.v33256, maskMove22), (EN.Certificate.SharedKeys.v33904, maskMove24), (EN.Certificate.SharedKeys.v33470, maskMove26), (EN.Certificate.SharedKeys.v34002, maskMove28), (EN.Certificate.SharedKeys.v34170, maskMove30), (EN.Certificate.SharedKeys.v34366, maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-576331) 67108864, #[(⟨6, 763, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06485, maskMove0), (EN.Certificate.SharedKeys.v16982, maskMove51), (EN.Certificate.SharedKeys.v17363, maskMove34), (EN.Certificate.SharedKeys.v19477, maskMove52), (EN.Certificate.SharedKeys.v19675, maskMove36), (EN.Certificate.SharedKeys.v19564, maskMove53), (EN.Certificate.SharedKeys.v19773, maskMove38), (EN.Certificate.SharedKeys.v23292, maskMove54), (EN.Certificate.SharedKeys.v23383, maskMove40), (EN.Certificate.SharedKeys.v24246, maskMove55), (EN.Certificate.SharedKeys.v24376, maskMove42), (EN.Certificate.SharedKeys.v26666, maskMove56), (EN.Certificate.SharedKeys.v26921, maskMove44), (EN.Certificate.SharedKeys.v27026, maskMove57), (EN.Certificate.SharedKeys.v27146, maskMove46), (EN.Certificate.SharedKeys.v31033, maskMove58), (EN.Certificate.SharedKeys.v31112, maskMove48), (EN.Certificate.SharedKeys.v24945, maskMove3), (EN.Certificate.SharedKeys.v25402, maskMove98), (EN.Certificate.SharedKeys.v27883, maskMove7), (EN.Certificate.SharedKeys.v29050, maskMove99), (EN.Certificate.SharedKeys.v29153, maskMove11), (EN.Certificate.SharedKeys.v29297, maskMove12), (EN.Certificate.SharedKeys.v31785, maskMove15), (EN.Certificate.SharedKeys.v31863, maskMove50), (EN.Certificate.SharedKeys.v32725, maskMove19), (EN.Certificate.SharedKeys.v32803, maskMove20), (EN.Certificate.SharedKeys.v33849, maskMove23), (EN.Certificate.SharedKeys.v33904, maskMove24), (EN.Certificate.SharedKeys.v33951, maskMove27), (EN.Certificate.SharedKeys.v34002, maskMove28), (EN.Certificate.SharedKeys.v34261, maskMove31), (EN.Certificate.SharedKeys.v34366, maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (294073) 67108864, #[(⟨6, 763, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6891, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06484, maskMove0), (EN.Certificate.SharedKeys.v18407, maskMove100), (EN.Certificate.SharedKeys.v18683, maskMove35), (EN.Certificate.SharedKeys.v19477, maskMove52), (EN.Certificate.SharedKeys.v19675, maskMove36), (EN.Certificate.SharedKeys.v22767, maskMove60), (EN.Certificate.SharedKeys.v23025, maskMove39), (EN.Certificate.SharedKeys.v23292, maskMove54), (EN.Certificate.SharedKeys.v23383, maskMove40), (EN.Certificate.SharedKeys.v25787, maskMove61), (EN.Certificate.SharedKeys.v25925, maskMove43), (EN.Certificate.SharedKeys.v26666, maskMove56), (EN.Certificate.SharedKeys.v26921, maskMove44), (EN.Certificate.SharedKeys.v30533, maskMove62), (EN.Certificate.SharedKeys.v30600, maskMove47), (EN.Certificate.SharedKeys.v31033, maskMove58), (EN.Certificate.SharedKeys.v31112, maskMove48), (EN.Certificate.SharedKeys.v27730, maskMove101), (EN.Certificate.SharedKeys.v28391, maskMove6), (EN.Certificate.SharedKeys.v27883, maskMove7), (EN.Certificate.SharedKeys.v29050, maskMove99), (EN.Certificate.SharedKeys.v31421, maskMove13), (EN.Certificate.SharedKeys.v31487, maskMove49), (EN.Certificate.SharedKeys.v31785, maskMove15), (EN.Certificate.SharedKeys.v31863, maskMove50), (EN.Certificate.SharedKeys.v33178, maskMove21), (EN.Certificate.SharedKeys.v33256, maskMove22), (EN.Certificate.SharedKeys.v33849, maskMove23), (EN.Certificate.SharedKeys.v33904, maskMove24), (EN.Certificate.SharedKeys.v34079, maskMove29), (EN.Certificate.SharedKeys.v34170, maskMove30), (EN.Certificate.SharedKeys.v34261, maskMove31), (EN.Certificate.SharedKeys.v34366, maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (436407) 67108864, #[(⟨6, 763, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6894, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06483, maskMove0), (EN.Certificate.SharedKeys.v18527, maskMove63), (EN.Certificate.SharedKeys.v18751, maskMove37), (EN.Certificate.SharedKeys.v19564, maskMove53), (EN.Certificate.SharedKeys.v19773, maskMove38), (EN.Certificate.SharedKeys.v22767, maskMove60), (EN.Certificate.SharedKeys.v23025, maskMove39), (EN.Certificate.SharedKeys.v23292, maskMove54), (EN.Certificate.SharedKeys.v23383, maskMove40), (EN.Certificate.SharedKeys.v26186, maskMove64), (EN.Certificate.SharedKeys.v26350, maskMove45), (EN.Certificate.SharedKeys.v27026, maskMove57), (EN.Certificate.SharedKeys.v27146, maskMove46), (EN.Certificate.SharedKeys.v30533, maskMove62), (EN.Certificate.SharedKeys.v30600, maskMove47), (EN.Certificate.SharedKeys.v31033, maskMove58), (EN.Certificate.SharedKeys.v31112, maskMove48), (EN.Certificate.SharedKeys.v28492, maskMove9), (EN.Certificate.SharedKeys.v28613, maskMove10), (EN.Certificate.SharedKeys.v29153, maskMove11), (EN.Certificate.SharedKeys.v29297, maskMove12), (EN.Certificate.SharedKeys.v31421, maskMove13), (EN.Certificate.SharedKeys.v31487, maskMove49), (EN.Certificate.SharedKeys.v31785, maskMove15), (EN.Certificate.SharedKeys.v31863, maskMove50), (EN.Certificate.SharedKeys.v33392, maskMove25), (EN.Certificate.SharedKeys.v33470, maskMove26), (EN.Certificate.SharedKeys.v33951, maskMove27), (EN.Certificate.SharedKeys.v34002, maskMove28), (EN.Certificate.SharedKeys.v34079, maskMove29), (EN.Certificate.SharedKeys.v34170, maskMove30), (EN.Certificate.SharedKeys.v34261, maskMove31), (EN.Certificate.SharedKeys.v34366, maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07424
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07440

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
  source := 526811
  destination := 39527
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 526843
  destination := 39543
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 527835
  destination := 41959
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 527867
  destination := 41967
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 543195
  destination := 43879
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 543227
  destination := 43887
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 544219
  destination := 44011
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 544251
  destination := 44015
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 657883
  destination := 43894
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 657915
  destination := 43901
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 658907
  destination := 44025
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 658939
  destination := 44027
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 674267
  destination := 48053
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 674299
  destination := 48055
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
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
  source := 1575387
  destination := 48694
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1575419
  destination := 48695
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1576411
  destination := 48758
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1576443
  destination := 48759
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1591771
  destination := 48822
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1591803
  destination := 48823
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1592795
  destination := 48886
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1592827
  destination := 48887
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1706459
  destination := 48826
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1706491
  destination := 48827
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1707483
  destination := 48890
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1707515
  destination := 48891
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1722843
  destination := 48892
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1722875
  destination := 48893
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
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
  source := 1051099
  destination := 42221
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 1051131
  destination := 42423
  witness := ⟨#[0, 1, 3, 4, 6, 2, 5], #[0, 1, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 1052123
  destination := 42235
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 1052155
  destination := 42487
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 1067483
  destination := 44403
  witness := ⟨#[2, 0, 1, 6, 5, 3, 4], #[1, 2, 0, 5, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 1067515
  destination := 44471
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 1068507
  destination := 44407
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 1068539
  destination := 44535
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1182171
  destination := 44473
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1182203
  destination := 44475
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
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
  source := 1183227
  destination := 44539
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1198555
  destination := 48565
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1198587
  destination := 48567
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1199579
  destination := 48629
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1199611
  destination := 48631
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 3
  source := 223
  destination := 223
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 4
  source := 943
  destination := 763
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 4
  source := 959
  destination := 959
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 4
  source := 2991
  destination := 1915
  witness := ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 4
  source := 3007
  destination := 1919
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 4
  source := 9135
  destination := 1917
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 9151
  destination := 2015
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 4
  source := 11183
  destination := 6011
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 4
  source := 11199
  destination := 6015
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 17327
  destination := 5943
  witness := ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 17343
  destination := 5951
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 19375
  destination := 6011
  witness := ⟨#[1, 2, 0, 5, 3, 4], #[2, 0, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 19391
  destination := 6015
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 25519
  destination := 7101
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 25535
  destination := 7103
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 27567
  destination := 7166
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 27583
  destination := 7167
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 703
  destination := 703
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 2751
  destination := 959
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 8895
  destination := 1887
  witness := ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 10943
  destination := 5951
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 17087
  destination := 1887
  witness := ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 19135
  destination := 2015
  witness := ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 25279
  destination := 7071
  witness := ⟨#[0, 2, 5, 1, 3, 4], #[0, 3, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 27327
  destination := 7103
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 2735
  destination := 763
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 10927
  destination := 5943
  witness := ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 19119
  destination := 1917
  witness := ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 27311
  destination := 7101
  witness := ⟨#[1, 5, 0, 4, 2, 3], #[2, 0, 4, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 8879
  destination := 1781
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 25263
  destination := 6010
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 17071
  destination := 1781
  witness := ⟨#[1, 3, 2, 4, 0, 5], #[4, 0, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 2555
  destination := 2555
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 3579
  destination := 3067
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 18939
  destination := 6907
  witness := ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 19963
  destination := 7159
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 133627
  destination := 6909
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 134651
  destination := 7165
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 150011
  destination := 39675
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 151035
  destination := 39927
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 1052155
  destination := 42487
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 1068539
  destination := 44535
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 3547
  destination := 2927
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 19931
  destination := 7155
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 134619
  destination := 7157
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 151003
  destination := 39923
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 18907
  destination := 6891
  witness := ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 149979
  destination := 39667
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 1067483
  destination := 44403
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 133595
  destination := 6894
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 4
  source := 10927
  destination := 5943
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 4
  source := 27311
  destination := 7101
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-76533) 67108864, #[(⟨6, 763, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39527, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06482, maskMove0), (EN.Certificate.SharedKeys.v21879, maskMove1), (EN.Certificate.SharedKeys.v22295, maskMove2), (EN.Certificate.SharedKeys.v24246, maskMove3), (EN.Certificate.SharedKeys.v24376, maskMove4), (EN.Certificate.SharedKeys.v25787, maskMove5), (EN.Certificate.SharedKeys.v25925, maskMove6), (EN.Certificate.SharedKeys.v26666, maskMove7), (EN.Certificate.SharedKeys.v26921, maskMove8), (EN.Certificate.SharedKeys.v26186, maskMove9), (EN.Certificate.SharedKeys.v26350, maskMove10), (EN.Certificate.SharedKeys.v27026, maskMove11), (EN.Certificate.SharedKeys.v27146, maskMove12), (EN.Certificate.SharedKeys.v30533, maskMove13), (EN.Certificate.SharedKeys.v30600, maskMove14), (EN.Certificate.SharedKeys.v31033, maskMove15), (EN.Certificate.SharedKeys.v31112, maskMove16), (EN.Certificate.SharedKeys.v32225, maskMove17), (EN.Certificate.SharedKeys.v32291, maskMove18), (EN.Certificate.SharedKeys.v32725, maskMove19), (EN.Certificate.SharedKeys.v32803, maskMove20), (EN.Certificate.SharedKeys.v33178, maskMove21), (EN.Certificate.SharedKeys.v33256, maskMove22), (EN.Certificate.SharedKeys.v33849, maskMove23), (EN.Certificate.SharedKeys.v33904, maskMove24), (EN.Certificate.SharedKeys.v33392, maskMove25), (EN.Certificate.SharedKeys.v33470, maskMove26), (EN.Certificate.SharedKeys.v33951, maskMove27), (EN.Certificate.SharedKeys.v34002, maskMove28), (EN.Certificate.SharedKeys.v34079, maskMove29), (EN.Certificate.SharedKeys.v34170, maskMove30), (EN.Certificate.SharedKeys.v34261, maskMove31), (EN.Certificate.SharedKeys.v34366, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (24743) 8388608, #[(⟨6, 763, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42221, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06481, maskMove0), (EN.Certificate.SharedKeys.v24724, maskMove33), (EN.Certificate.SharedKeys.v25212, maskMove34), (EN.Certificate.SharedKeys.v24945, maskMove35), (EN.Certificate.SharedKeys.v25402, maskMove36), (EN.Certificate.SharedKeys.v27730, maskMove37), (EN.Certificate.SharedKeys.v28391, maskMove38), (EN.Certificate.SharedKeys.v27883, maskMove39), (EN.Certificate.SharedKeys.v29050, maskMove40), (EN.Certificate.SharedKeys.v28492, maskMove41), (EN.Certificate.SharedKeys.v28613, maskMove42), (EN.Certificate.SharedKeys.v29153, maskMove43), (EN.Certificate.SharedKeys.v29297, maskMove44), (EN.Certificate.SharedKeys.v31421, maskMove45), (EN.Certificate.SharedKeys.v31487, maskMove46), (EN.Certificate.SharedKeys.v31785, maskMove47), (EN.Certificate.SharedKeys.v31863, maskMove48), (EN.Certificate.SharedKeys.v32225, maskMove17), (EN.Certificate.SharedKeys.v32291, maskMove18), (EN.Certificate.SharedKeys.v32725, maskMove19), (EN.Certificate.SharedKeys.v32803, maskMove20), (EN.Certificate.SharedKeys.v33178, maskMove21), (EN.Certificate.SharedKeys.v33256, maskMove22), (EN.Certificate.SharedKeys.v33849, maskMove23), (EN.Certificate.SharedKeys.v33904, maskMove24), (EN.Certificate.SharedKeys.v33392, maskMove25), (EN.Certificate.SharedKeys.v33470, maskMove26), (EN.Certificate.SharedKeys.v33951, maskMove27), (EN.Certificate.SharedKeys.v34002, maskMove28), (EN.Certificate.SharedKeys.v34079, maskMove29), (EN.Certificate.SharedKeys.v34170, maskMove30), (EN.Certificate.SharedKeys.v34261, maskMove31), (EN.Certificate.SharedKeys.v34366, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 3), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-698855) 33554432, #[(⟨5, 223, 2, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 223, 2, 4, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 763, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02972, maskMove49), (EN.Certificate.SharedKeys.v06493, maskMove50), (EN.Certificate.SharedKeys.v07966, maskMove51), (EN.Certificate.SharedKeys.v10246, maskMove52), (EN.Certificate.SharedKeys.v10842, maskMove53), (EN.Certificate.SharedKeys.v10501, maskMove54), (EN.Certificate.SharedKeys.v11325, maskMove55), (EN.Certificate.SharedKeys.v13693, maskMove56), (EN.Certificate.SharedKeys.v14188, maskMove57), (EN.Certificate.SharedKeys.v12702, maskMove58), (EN.Certificate.SharedKeys.v13297, maskMove59), (EN.Certificate.SharedKeys.v13698, maskMove60), (EN.Certificate.SharedKeys.v14219, maskMove61), (EN.Certificate.SharedKeys.v14750, maskMove62), (EN.Certificate.SharedKeys.v14986, maskMove63), (EN.Certificate.SharedKeys.v15223, maskMove64), (EN.Certificate.SharedKeys.v15385, maskMove65)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 3), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (292799) 67108864, #[(⟨5, 223, 2, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 223, 2, 4, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 703, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02977, maskMove49), (EN.Certificate.SharedKeys.v05764, maskMove66), (EN.Certificate.SharedKeys.v07966, maskMove51), (EN.Certificate.SharedKeys.v07998, maskMove67), (EN.Certificate.SharedKeys.v10842, maskMove53), (EN.Certificate.SharedKeys.v10102, maskMove68), (EN.Certificate.SharedKeys.v11325, maskMove55), (EN.Certificate.SharedKeys.v13258, maskMove69), (EN.Certificate.SharedKeys.v14188, maskMove57), (EN.Certificate.SharedKeys.v10167, maskMove70), (EN.Certificate.SharedKeys.v13297, maskMove59), (EN.Certificate.SharedKeys.v11404, maskMove71), (EN.Certificate.SharedKeys.v14219, maskMove61), (EN.Certificate.SharedKeys.v14631, maskMove72), (EN.Certificate.SharedKeys.v14986, maskMove63), (EN.Certificate.SharedKeys.v15028, maskMove73), (EN.Certificate.SharedKeys.v15385, maskMove65)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 3), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-1833407) 33554432, #[(⟨5, 223, 2, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 223, 2, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 763, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02971, maskMove49), (EN.Certificate.SharedKeys.v06498, maskMove74), (EN.Certificate.SharedKeys.v07998, maskMove67), (EN.Certificate.SharedKeys.v10246, maskMove52), (EN.Certificate.SharedKeys.v10842, maskMove53), (EN.Certificate.SharedKeys.v12687, maskMove75), (EN.Certificate.SharedKeys.v13258, maskMove69), (EN.Certificate.SharedKeys.v13693, maskMove56), (EN.Certificate.SharedKeys.v14188, maskMove57), (EN.Certificate.SharedKeys.v10512, maskMove76), (EN.Certificate.SharedKeys.v11404, maskMove71), (EN.Certificate.SharedKeys.v13698, maskMove60), (EN.Certificate.SharedKeys.v14219, maskMove61), (EN.Certificate.SharedKeys.v14834, maskMove77), (EN.Certificate.SharedKeys.v15028, maskMove73), (EN.Certificate.SharedKeys.v15223, maskMove64), (EN.Certificate.SharedKeys.v15385, maskMove65)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 3), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (152459) 67108864, #[(⟨5, 223, 2, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 223, 2, 4, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 1781, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02970, maskMove49), (EN.Certificate.SharedKeys.v08702, maskMove78), (EN.Certificate.SharedKeys.v10102, maskMove68), (EN.Certificate.SharedKeys.v10501, maskMove54), (EN.Certificate.SharedKeys.v11325, maskMove55), (EN.Certificate.SharedKeys.v12687, maskMove75), (EN.Certificate.SharedKeys.v13258, maskMove69), (EN.Certificate.SharedKeys.v13693, maskMove56), (EN.Certificate.SharedKeys.v14188, maskMove57), (EN.Certificate.SharedKeys.v13515, maskMove79), (EN.Certificate.SharedKeys.v14631, maskMove72), (EN.Certificate.SharedKeys.v14750, maskMove62), (EN.Certificate.SharedKeys.v14986, maskMove63), (EN.Certificate.SharedKeys.v14834, maskMove77), (EN.Certificate.SharedKeys.v15028, maskMove73), (EN.Certificate.SharedKeys.v15223, maskMove64), (EN.Certificate.SharedKeys.v15385, maskMove65)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 3), (1, 2), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-607729) 67108864, #[(⟨5, 223, 2, 4, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 223, 2, 4, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 1781, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 2, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02969, maskMove49), (EN.Certificate.SharedKeys.v08876, maskMove80), (EN.Certificate.SharedKeys.v10167, maskMove70), (EN.Certificate.SharedKeys.v12702, maskMove58), (EN.Certificate.SharedKeys.v13297, maskMove59), (EN.Certificate.SharedKeys.v10512, maskMove76), (EN.Certificate.SharedKeys.v11404, maskMove71), (EN.Certificate.SharedKeys.v13698, maskMove60), (EN.Certificate.SharedKeys.v14219, maskMove61), (EN.Certificate.SharedKeys.v13515, maskMove79), (EN.Certificate.SharedKeys.v14631, maskMove72), (EN.Certificate.SharedKeys.v14750, maskMove62), (EN.Certificate.SharedKeys.v14986, maskMove63), (EN.Certificate.SharedKeys.v14834, maskMove77), (EN.Certificate.SharedKeys.v15028, maskMove73), (EN.Certificate.SharedKeys.v15223, maskMove64), (EN.Certificate.SharedKeys.v15385, maskMove65)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-767131) 33554432, #[(⟨6, 763, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06493, maskMove0), (EN.Certificate.SharedKeys.v16591, maskMove81), (EN.Certificate.SharedKeys.v17364, maskMove82), (EN.Certificate.SharedKeys.v18686, maskMove83), (EN.Certificate.SharedKeys.v19677, maskMove84), (EN.Certificate.SharedKeys.v18750, maskMove85), (EN.Certificate.SharedKeys.v19772, maskMove86), (EN.Certificate.SharedKeys.v23026, maskMove87), (EN.Certificate.SharedKeys.v23385, maskMove88), (EN.Certificate.SharedKeys.v22296, maskMove2), (EN.Certificate.SharedKeys.v24378, maskMove4), (EN.Certificate.SharedKeys.v25929, maskMove6), (EN.Certificate.SharedKeys.v26924, maskMove8), (EN.Certificate.SharedKeys.v26348, maskMove10), (EN.Certificate.SharedKeys.v27145, maskMove12), (EN.Certificate.SharedKeys.v30601, maskMove14), (EN.Certificate.SharedKeys.v31113, maskMove16), (EN.Certificate.SharedKeys.v25213, maskMove34), (EN.Certificate.SharedKeys.v25412, maskMove89), (EN.Certificate.SharedKeys.v28392, maskMove38), (EN.Certificate.SharedKeys.v29061, maskMove90), (EN.Certificate.SharedKeys.v28612, maskMove42), (EN.Certificate.SharedKeys.v29296, maskMove44), (EN.Certificate.SharedKeys.v31488, maskMove46), (EN.Certificate.SharedKeys.v31864, maskMove48), (EN.Certificate.SharedKeys.v32292, maskMove18), (EN.Certificate.SharedKeys.v32804, maskMove20), (EN.Certificate.SharedKeys.v33257, maskMove22), (EN.Certificate.SharedKeys.v33905, maskMove24), (EN.Certificate.SharedKeys.v33469, maskMove26), (EN.Certificate.SharedKeys.v34001, maskMove28), (EN.Certificate.SharedKeys.v34171, maskMove30), (EN.Certificate.SharedKeys.v34367, maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-3417603) 67108864, #[(⟨6, 763, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06492, maskMove0), (EN.Certificate.SharedKeys.v16989, maskMove91), (EN.Certificate.SharedKeys.v17364, maskMove82), (EN.Certificate.SharedKeys.v19478, maskMove92), (EN.Certificate.SharedKeys.v19677, maskMove84), (EN.Certificate.SharedKeys.v19563, maskMove93), (EN.Certificate.SharedKeys.v19772, maskMove86), (EN.Certificate.SharedKeys.v23293, maskMove94), (EN.Certificate.SharedKeys.v23385, maskMove88), (EN.Certificate.SharedKeys.v24249, maskMove3), (EN.Certificate.SharedKeys.v24378, maskMove4), (EN.Certificate.SharedKeys.v26669, maskMove7), (EN.Certificate.SharedKeys.v26924, maskMove8), (EN.Certificate.SharedKeys.v27025, maskMove11), (EN.Certificate.SharedKeys.v27145, maskMove12), (EN.Certificate.SharedKeys.v31034, maskMove15), (EN.Certificate.SharedKeys.v31113, maskMove16), (EN.Certificate.SharedKeys.v24960, maskMove35), (EN.Certificate.SharedKeys.v25412, maskMove89), (EN.Certificate.SharedKeys.v27900, maskMove39), (EN.Certificate.SharedKeys.v29061, maskMove90), (EN.Certificate.SharedKeys.v29152, maskMove43), (EN.Certificate.SharedKeys.v29296, maskMove44), (EN.Certificate.SharedKeys.v31786, maskMove47), (EN.Certificate.SharedKeys.v31864, maskMove48), (EN.Certificate.SharedKeys.v32726, maskMove19), (EN.Certificate.SharedKeys.v32804, maskMove20), (EN.Certificate.SharedKeys.v33850, maskMove23), (EN.Certificate.SharedKeys.v33905, maskMove24), (EN.Certificate.SharedKeys.v33950, maskMove27), (EN.Certificate.SharedKeys.v34001, maskMove28), (EN.Certificate.SharedKeys.v34262, maskMove31), (EN.Certificate.SharedKeys.v34367, maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-879421) 67108864, #[(⟨6, 763, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6891, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06491, maskMove0), (EN.Certificate.SharedKeys.v18410, maskMove95), (EN.Certificate.SharedKeys.v18686, maskMove83), (EN.Certificate.SharedKeys.v19478, maskMove92), (EN.Certificate.SharedKeys.v19677, maskMove84), (EN.Certificate.SharedKeys.v22768, maskMove96), (EN.Certificate.SharedKeys.v23026, maskMove87), (EN.Certificate.SharedKeys.v23293, maskMove94), (EN.Certificate.SharedKeys.v23385, maskMove88), (EN.Certificate.SharedKeys.v25791, maskMove5), (EN.Certificate.SharedKeys.v25929, maskMove6), (EN.Certificate.SharedKeys.v26669, maskMove7), (EN.Certificate.SharedKeys.v26924, maskMove8), (EN.Certificate.SharedKeys.v30534, maskMove13), (EN.Certificate.SharedKeys.v30601, maskMove14), (EN.Certificate.SharedKeys.v31034, maskMove15), (EN.Certificate.SharedKeys.v31113, maskMove16), (EN.Certificate.SharedKeys.v27738, maskMove97), (EN.Certificate.SharedKeys.v28392, maskMove38), (EN.Certificate.SharedKeys.v27900, maskMove39), (EN.Certificate.SharedKeys.v29061, maskMove90), (EN.Certificate.SharedKeys.v31422, maskMove45), (EN.Certificate.SharedKeys.v31488, maskMove46), (EN.Certificate.SharedKeys.v31786, maskMove47), (EN.Certificate.SharedKeys.v31864, maskMove48), (EN.Certificate.SharedKeys.v33179, maskMove21), (EN.Certificate.SharedKeys.v33257, maskMove22), (EN.Certificate.SharedKeys.v33850, maskMove23), (EN.Certificate.SharedKeys.v33905, maskMove24), (EN.Certificate.SharedKeys.v34080, maskMove29), (EN.Certificate.SharedKeys.v34171, maskMove30), (EN.Certificate.SharedKeys.v34262, maskMove31), (EN.Certificate.SharedKeys.v34367, maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-290623) 67108864, #[(⟨6, 763, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6894, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06490, maskMove0), (EN.Certificate.SharedKeys.v18524, maskMove98), (EN.Certificate.SharedKeys.v18750, maskMove85), (EN.Certificate.SharedKeys.v19563, maskMove93), (EN.Certificate.SharedKeys.v19772, maskMove86), (EN.Certificate.SharedKeys.v22768, maskMove96), (EN.Certificate.SharedKeys.v23026, maskMove87), (EN.Certificate.SharedKeys.v23293, maskMove94), (EN.Certificate.SharedKeys.v23385, maskMove88), (EN.Certificate.SharedKeys.v26182, maskMove9), (EN.Certificate.SharedKeys.v26348, maskMove10), (EN.Certificate.SharedKeys.v27025, maskMove11), (EN.Certificate.SharedKeys.v27145, maskMove12), (EN.Certificate.SharedKeys.v30534, maskMove13), (EN.Certificate.SharedKeys.v30601, maskMove14), (EN.Certificate.SharedKeys.v31034, maskMove15), (EN.Certificate.SharedKeys.v31113, maskMove16), (EN.Certificate.SharedKeys.v28491, maskMove41), (EN.Certificate.SharedKeys.v28612, maskMove42), (EN.Certificate.SharedKeys.v29152, maskMove43), (EN.Certificate.SharedKeys.v29296, maskMove44), (EN.Certificate.SharedKeys.v31422, maskMove45), (EN.Certificate.SharedKeys.v31488, maskMove46), (EN.Certificate.SharedKeys.v31786, maskMove47), (EN.Certificate.SharedKeys.v31864, maskMove48), (EN.Certificate.SharedKeys.v33391, maskMove25), (EN.Certificate.SharedKeys.v33469, maskMove26), (EN.Certificate.SharedKeys.v33950, maskMove27), (EN.Certificate.SharedKeys.v34001, maskMove28), (EN.Certificate.SharedKeys.v34080, maskMove29), (EN.Certificate.SharedKeys.v34171, maskMove30), (EN.Certificate.SharedKeys.v34262, maskMove31), (EN.Certificate.SharedKeys.v34367, maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (246577) 67108864, #[(⟨6, 763, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 1, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39527, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06489, maskMove0), (EN.Certificate.SharedKeys.v21880, maskMove1), (EN.Certificate.SharedKeys.v22296, maskMove2), (EN.Certificate.SharedKeys.v24249, maskMove3), (EN.Certificate.SharedKeys.v24378, maskMove4), (EN.Certificate.SharedKeys.v25791, maskMove5), (EN.Certificate.SharedKeys.v25929, maskMove6), (EN.Certificate.SharedKeys.v26669, maskMove7), (EN.Certificate.SharedKeys.v26924, maskMove8), (EN.Certificate.SharedKeys.v26182, maskMove9), (EN.Certificate.SharedKeys.v26348, maskMove10), (EN.Certificate.SharedKeys.v27025, maskMove11), (EN.Certificate.SharedKeys.v27145, maskMove12), (EN.Certificate.SharedKeys.v30534, maskMove13), (EN.Certificate.SharedKeys.v30601, maskMove14), (EN.Certificate.SharedKeys.v31034, maskMove15), (EN.Certificate.SharedKeys.v31113, maskMove16), (EN.Certificate.SharedKeys.v32226, maskMove17), (EN.Certificate.SharedKeys.v32292, maskMove18), (EN.Certificate.SharedKeys.v32726, maskMove19), (EN.Certificate.SharedKeys.v32804, maskMove20), (EN.Certificate.SharedKeys.v33179, maskMove21), (EN.Certificate.SharedKeys.v33257, maskMove22), (EN.Certificate.SharedKeys.v33850, maskMove23), (EN.Certificate.SharedKeys.v33905, maskMove24), (EN.Certificate.SharedKeys.v33391, maskMove25), (EN.Certificate.SharedKeys.v33469, maskMove26), (EN.Certificate.SharedKeys.v33950, maskMove27), (EN.Certificate.SharedKeys.v34001, maskMove28), (EN.Certificate.SharedKeys.v34080, maskMove29), (EN.Certificate.SharedKeys.v34171, maskMove30), (EN.Certificate.SharedKeys.v34262, maskMove31), (EN.Certificate.SharedKeys.v34367, maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-367645) 16777216, #[(⟨6, 763, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42221, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06488, maskMove0), (EN.Certificate.SharedKeys.v24731, maskMove33), (EN.Certificate.SharedKeys.v25213, maskMove34), (EN.Certificate.SharedKeys.v24960, maskMove35), (EN.Certificate.SharedKeys.v25412, maskMove89), (EN.Certificate.SharedKeys.v27738, maskMove97), (EN.Certificate.SharedKeys.v28392, maskMove38), (EN.Certificate.SharedKeys.v27900, maskMove39), (EN.Certificate.SharedKeys.v29061, maskMove90), (EN.Certificate.SharedKeys.v28491, maskMove41), (EN.Certificate.SharedKeys.v28612, maskMove42), (EN.Certificate.SharedKeys.v29152, maskMove43), (EN.Certificate.SharedKeys.v29296, maskMove44), (EN.Certificate.SharedKeys.v31422, maskMove45), (EN.Certificate.SharedKeys.v31488, maskMove46), (EN.Certificate.SharedKeys.v31786, maskMove47), (EN.Certificate.SharedKeys.v31864, maskMove48), (EN.Certificate.SharedKeys.v32226, maskMove17), (EN.Certificate.SharedKeys.v32292, maskMove18), (EN.Certificate.SharedKeys.v32726, maskMove19), (EN.Certificate.SharedKeys.v32804, maskMove20), (EN.Certificate.SharedKeys.v33179, maskMove21), (EN.Certificate.SharedKeys.v33257, maskMove22), (EN.Certificate.SharedKeys.v33850, maskMove23), (EN.Certificate.SharedKeys.v33905, maskMove24), (EN.Certificate.SharedKeys.v33391, maskMove25), (EN.Certificate.SharedKeys.v33469, maskMove26), (EN.Certificate.SharedKeys.v33950, maskMove27), (EN.Certificate.SharedKeys.v34001, maskMove28), (EN.Certificate.SharedKeys.v34080, maskMove29), (EN.Certificate.SharedKeys.v34171, maskMove30), (EN.Certificate.SharedKeys.v34262, maskMove31), (EN.Certificate.SharedKeys.v34367, maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 3), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-1572551) 33554432, #[(⟨5, 223, 2, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 223, 2, 4, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 763, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02967, maskMove49), (EN.Certificate.SharedKeys.v06500, maskMove74), (EN.Certificate.SharedKeys.v07999, maskMove67), (EN.Certificate.SharedKeys.v10245, maskMove52), (EN.Certificate.SharedKeys.v10841, maskMove53), (EN.Certificate.SharedKeys.v12688, maskMove99), (EN.Certificate.SharedKeys.v13257, maskMove69), (EN.Certificate.SharedKeys.v13691, maskMove56), (EN.Certificate.SharedKeys.v14187, maskMove57), (EN.Certificate.SharedKeys.v10515, maskMove76), (EN.Certificate.SharedKeys.v11406, maskMove71), (EN.Certificate.SharedKeys.v13700, maskMove60), (EN.Certificate.SharedKeys.v14220, maskMove61), (EN.Certificate.SharedKeys.v14836, maskMove100), (EN.Certificate.SharedKeys.v15031, maskMove73), (EN.Certificate.SharedKeys.v15222, maskMove64), (EN.Certificate.SharedKeys.v15384, maskMove65)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 3), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-17053) 2097152, #[(⟨5, 223, 2, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 223, 2, 4, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02976, maskMove49), (EN.Certificate.SharedKeys.v05763, maskMove66), (EN.Certificate.SharedKeys.v07965, maskMove51), (EN.Certificate.SharedKeys.v07999, maskMove67), (EN.Certificate.SharedKeys.v10841, maskMove53), (EN.Certificate.SharedKeys.v10101, maskMove68), (EN.Certificate.SharedKeys.v11323, maskMove55), (EN.Certificate.SharedKeys.v13257, maskMove69), (EN.Certificate.SharedKeys.v14187, maskMove57), (EN.Certificate.SharedKeys.v10168, maskMove70), (EN.Certificate.SharedKeys.v13298, maskMove59), (EN.Certificate.SharedKeys.v11406, maskMove71), (EN.Certificate.SharedKeys.v14220, maskMove61), (EN.Certificate.SharedKeys.v14628, maskMove72), (EN.Certificate.SharedKeys.v14983, maskMove63), (EN.Certificate.SharedKeys.v15031, maskMove73), (EN.Certificate.SharedKeys.v15384, maskMove65)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 3), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-2195345) 33554432, #[(⟨5, 223, 2, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 223, 2, 4, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 763, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02971, maskMove49), (EN.Certificate.SharedKeys.v06491, maskMove50), (EN.Certificate.SharedKeys.v07965, maskMove51), (EN.Certificate.SharedKeys.v10245, maskMove52), (EN.Certificate.SharedKeys.v10841, maskMove53), (EN.Certificate.SharedKeys.v10498, maskMove54), (EN.Certificate.SharedKeys.v11323, maskMove55), (EN.Certificate.SharedKeys.v13691, maskMove56), (EN.Certificate.SharedKeys.v14187, maskMove57), (EN.Certificate.SharedKeys.v12699, maskMove58), (EN.Certificate.SharedKeys.v13298, maskMove59), (EN.Certificate.SharedKeys.v13700, maskMove60), (EN.Certificate.SharedKeys.v14220, maskMove61), (EN.Certificate.SharedKeys.v14747, maskMove62), (EN.Certificate.SharedKeys.v14983, maskMove63), (EN.Certificate.SharedKeys.v15222, maskMove64), (EN.Certificate.SharedKeys.v15384, maskMove65)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07440
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07456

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
  source := 17071
  destination := 1781
  witness := ⟨#[1, 3, 2, 4, 0, 5], #[4, 0, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 17087
  destination := 1887
  witness := ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 4
  source := 17327
  destination := 5943
  witness := ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 4
  source := 17343
  destination := 5951
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 4
  source := 19119
  destination := 1917
  witness := ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 19135
  destination := 2015
  witness := ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 4
  source := 19375
  destination := 6011
  witness := ⟨#[1, 2, 0, 5, 3, 4], #[2, 0, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 4
  source := 19391
  destination := 6015
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 4
  source := 25263
  destination := 6010
  witness := ⟨#[2, 3, 4, 0, 1, 5], #[3, 4, 0, 1, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 25279
  destination := 7071
  witness := ⟨#[0, 2, 5, 1, 3, 4], #[0, 3, 1, 4, 5, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 25519
  destination := 7101
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 25535
  destination := 7103
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 4
  source := 27311
  destination := 7101
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 27327
  destination := 7103
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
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
  source := 8879
  destination := 1781
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 4
  source := 8895
  destination := 1887
  witness := ⟨#[0, 2, 3, 1, 4, 5], #[0, 3, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 4
  source := 9135
  destination := 1917
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 4
  source := 9151
  destination := 2015
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 4
  source := 10927
  destination := 5943
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 4
  source := 10943
  destination := 5951
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 4
  source := 11183
  destination := 6011
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 4
  source := 11199
  destination := 6015
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 4
  source := 763
  destination := 763
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 2555
  destination := 2555
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 3579
  destination := 3067
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 18939
  destination := 6907
  witness := ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 19963
  destination := 7159
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 133627
  destination := 6909
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 134651
  destination := 7165
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 150011
  destination := 39675
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 151035
  destination := 39927
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 526843
  destination := 39543
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 527867
  destination := 41967
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 543227
  destination := 43887
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 544251
  destination := 44015
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 657915
  destination := 43901
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 658939
  destination := 44027
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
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
  source := 675323
  destination := 48119
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1051131
  destination := 42423
  witness := ⟨#[0, 1, 3, 4, 6, 2, 5], #[0, 1, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1052155
  destination := 42487
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1067515
  destination := 44471
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1068539
  destination := 44535
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1182203
  destination := 44475
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1183227
  destination := 44539
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1198587
  destination := 48567
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1199611
  destination := 48631
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1575419
  destination := 48695
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1576443
  destination := 48759
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1591803
  destination := 48823
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1592827
  destination := 48887
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1706491
  destination := 48827
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1707515
  destination := 48891
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1722875
  destination := 48893
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1723899
  destination := 48895
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 3547
  destination := 2927
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 19931
  destination := 7155
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 134619
  destination := 7157
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 151003
  destination := 39923
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 527835
  destination := 41959
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 544219
  destination := 44011
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 658907
  destination := 44025
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 675291
  destination := 48117
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 1052123
  destination := 42235
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 1068507
  destination := 44407
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 1183195
  destination := 44537
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 1199579
  destination := 48629
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 1576411
  destination := 48758
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1592795
  destination := 48886
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1707483
  destination := 48890
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1723867
  destination := 48894
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 18907
  destination := 6891
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 149979
  destination := 39667
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 543195
  destination := 43879
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 674267
  destination := 48053
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1067483
  destination := 44403
  witness := ⟨#[2, 0, 1, 6, 5, 3, 4], #[1, 2, 0, 5, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1198555
  destination := 48565
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1591771
  destination := 48822
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 1722843
  destination := 48892
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 133595
  destination := 6894
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 657883
  destination := 43894
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 1182171
  destination := 44473
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1706459
  destination := 48826
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 526811
  destination := 39527
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 1575387
  destination := 48694
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 1051099
  destination := 42221
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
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
  source := 2751
  destination := 959
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 2991
  destination := 1915
  witness := ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 3007
  destination := 1919
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 10927
  destination := 5943
  witness := ⟨#[2, 3, 0, 1, 4, 5], #[2, 3, 0, 1, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 27311
  destination := 7101
  witness := ⟨#[1, 5, 0, 4, 2, 3], #[2, 0, 4, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 703
  destination := 703
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 959
  destination := 959
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 8895
  destination := 1887
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 25279
  destination := 7071
  witness := ⟨#[0, 1, 5, 2, 4, 3], #[0, 1, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 4
  source := 943
  destination := 763
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 4
  source := 25519
  destination := 7101
  witness := ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 4
  source := 25263
  destination := 6010
  witness := ⟨#[2, 4, 3, 1, 0, 5], #[4, 3, 0, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 3), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-2552899) 67108864, #[(⟨5, 223, 2, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 223, 2, 4, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1781, 7, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02965, maskMove0), (EN.Certificate.SharedKeys.v08877, maskMove1), (EN.Certificate.SharedKeys.v10168, maskMove2), (EN.Certificate.SharedKeys.v12699, maskMove3), (EN.Certificate.SharedKeys.v13298, maskMove4), (EN.Certificate.SharedKeys.v10515, maskMove5), (EN.Certificate.SharedKeys.v11406, maskMove6), (EN.Certificate.SharedKeys.v13700, maskMove7), (EN.Certificate.SharedKeys.v14220, maskMove8), (EN.Certificate.SharedKeys.v13514, maskMove9), (EN.Certificate.SharedKeys.v14628, maskMove10), (EN.Certificate.SharedKeys.v14747, maskMove11), (EN.Certificate.SharedKeys.v14983, maskMove12), (EN.Certificate.SharedKeys.v14836, maskMove13), (EN.Certificate.SharedKeys.v15031, maskMove14), (EN.Certificate.SharedKeys.v15222, maskMove15), (EN.Certificate.SharedKeys.v15384, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨223, (0, 3), (1, 2), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-716197) 67108864, #[(⟨5, 223, 2, 4, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 223, 2, 4, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 1781, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 2, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 0, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7166, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02966, maskMove0), (EN.Certificate.SharedKeys.v08701, maskMove17), (EN.Certificate.SharedKeys.v10101, maskMove18), (EN.Certificate.SharedKeys.v10498, maskMove19), (EN.Certificate.SharedKeys.v11323, maskMove20), (EN.Certificate.SharedKeys.v12688, maskMove21), (EN.Certificate.SharedKeys.v13257, maskMove22), (EN.Certificate.SharedKeys.v13691, maskMove23), (EN.Certificate.SharedKeys.v14187, maskMove24), (EN.Certificate.SharedKeys.v13514, maskMove9), (EN.Certificate.SharedKeys.v14628, maskMove10), (EN.Certificate.SharedKeys.v14747, maskMove11), (EN.Certificate.SharedKeys.v14983, maskMove12), (EN.Certificate.SharedKeys.v14836, maskMove13), (EN.Certificate.SharedKeys.v15031, maskMove14), (EN.Certificate.SharedKeys.v15222, maskMove15), (EN.Certificate.SharedKeys.v15384, maskMove16)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-769165) 33554432, #[(⟨6, 763, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06500, maskMove25), (EN.Certificate.SharedKeys.v16592, maskMove26), (EN.Certificate.SharedKeys.v17365, maskMove27), (EN.Certificate.SharedKeys.v18687, maskMove28), (EN.Certificate.SharedKeys.v19678, maskMove29), (EN.Certificate.SharedKeys.v18752, maskMove30), (EN.Certificate.SharedKeys.v19775, maskMove31), (EN.Certificate.SharedKeys.v23027, maskMove32), (EN.Certificate.SharedKeys.v23386, maskMove33), (EN.Certificate.SharedKeys.v22293, maskMove34), (EN.Certificate.SharedKeys.v24377, maskMove35), (EN.Certificate.SharedKeys.v25928, maskMove36), (EN.Certificate.SharedKeys.v26923, maskMove37), (EN.Certificate.SharedKeys.v26349, maskMove38), (EN.Certificate.SharedKeys.v27147, maskMove39), (EN.Certificate.SharedKeys.v30602, maskMove40), (EN.Certificate.SharedKeys.v31114, maskMove41), (EN.Certificate.SharedKeys.v25214, maskMove42), (EN.Certificate.SharedKeys.v25413, maskMove43), (EN.Certificate.SharedKeys.v28393, maskMove44), (EN.Certificate.SharedKeys.v29062, maskMove45), (EN.Certificate.SharedKeys.v28614, maskMove46), (EN.Certificate.SharedKeys.v29298, maskMove47), (EN.Certificate.SharedKeys.v31489, maskMove48), (EN.Certificate.SharedKeys.v31865, maskMove49), (EN.Certificate.SharedKeys.v32293, maskMove50), (EN.Certificate.SharedKeys.v32805, maskMove51), (EN.Certificate.SharedKeys.v33258, maskMove52), (EN.Certificate.SharedKeys.v33906, maskMove53), (EN.Certificate.SharedKeys.v33471, maskMove54), (EN.Certificate.SharedKeys.v34003, maskMove55), (EN.Certificate.SharedKeys.v34172, maskMove56), (EN.Certificate.SharedKeys.v34368, maskMove57)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-2331065) 67108864, #[(⟨6, 763, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06499, maskMove25), (EN.Certificate.SharedKeys.v16995, maskMove58), (EN.Certificate.SharedKeys.v17365, maskMove27), (EN.Certificate.SharedKeys.v19479, maskMove59), (EN.Certificate.SharedKeys.v19678, maskMove29), (EN.Certificate.SharedKeys.v19566, maskMove60), (EN.Certificate.SharedKeys.v19775, maskMove31), (EN.Certificate.SharedKeys.v23294, maskMove61), (EN.Certificate.SharedKeys.v23386, maskMove33), (EN.Certificate.SharedKeys.v24247, maskMove62), (EN.Certificate.SharedKeys.v24377, maskMove35), (EN.Certificate.SharedKeys.v26668, maskMove63), (EN.Certificate.SharedKeys.v26923, maskMove37), (EN.Certificate.SharedKeys.v27027, maskMove64), (EN.Certificate.SharedKeys.v27147, maskMove39), (EN.Certificate.SharedKeys.v31035, maskMove65), (EN.Certificate.SharedKeys.v31114, maskMove41), (EN.Certificate.SharedKeys.v24966, maskMove66), (EN.Certificate.SharedKeys.v25413, maskMove43), (EN.Certificate.SharedKeys.v27907, maskMove67), (EN.Certificate.SharedKeys.v29062, maskMove45), (EN.Certificate.SharedKeys.v29154, maskMove68), (EN.Certificate.SharedKeys.v29298, maskMove47), (EN.Certificate.SharedKeys.v31787, maskMove69), (EN.Certificate.SharedKeys.v31865, maskMove49), (EN.Certificate.SharedKeys.v32727, maskMove70), (EN.Certificate.SharedKeys.v32805, maskMove51), (EN.Certificate.SharedKeys.v33851, maskMove71), (EN.Certificate.SharedKeys.v33906, maskMove53), (EN.Certificate.SharedKeys.v33952, maskMove72), (EN.Certificate.SharedKeys.v34003, maskMove55), (EN.Certificate.SharedKeys.v34263, maskMove73), (EN.Certificate.SharedKeys.v34368, maskMove57)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-359787) 16777216, #[(⟨6, 763, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 1, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6891, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06498, maskMove25), (EN.Certificate.SharedKeys.v18410, maskMove74), (EN.Certificate.SharedKeys.v18687, maskMove28), (EN.Certificate.SharedKeys.v19479, maskMove59), (EN.Certificate.SharedKeys.v19678, maskMove29), (EN.Certificate.SharedKeys.v22769, maskMove75), (EN.Certificate.SharedKeys.v23027, maskMove32), (EN.Certificate.SharedKeys.v23294, maskMove61), (EN.Certificate.SharedKeys.v23386, maskMove33), (EN.Certificate.SharedKeys.v25790, maskMove76), (EN.Certificate.SharedKeys.v25928, maskMove36), (EN.Certificate.SharedKeys.v26668, maskMove63), (EN.Certificate.SharedKeys.v26923, maskMove37), (EN.Certificate.SharedKeys.v30535, maskMove77), (EN.Certificate.SharedKeys.v30602, maskMove40), (EN.Certificate.SharedKeys.v31035, maskMove65), (EN.Certificate.SharedKeys.v31114, maskMove41), (EN.Certificate.SharedKeys.v27738, maskMove78), (EN.Certificate.SharedKeys.v28393, maskMove44), (EN.Certificate.SharedKeys.v27907, maskMove67), (EN.Certificate.SharedKeys.v29062, maskMove45), (EN.Certificate.SharedKeys.v31423, maskMove79), (EN.Certificate.SharedKeys.v31489, maskMove48), (EN.Certificate.SharedKeys.v31787, maskMove69), (EN.Certificate.SharedKeys.v31865, maskMove49), (EN.Certificate.SharedKeys.v33180, maskMove80), (EN.Certificate.SharedKeys.v33258, maskMove52), (EN.Certificate.SharedKeys.v33851, maskMove71), (EN.Certificate.SharedKeys.v33906, maskMove53), (EN.Certificate.SharedKeys.v34081, maskMove81), (EN.Certificate.SharedKeys.v34172, maskMove56), (EN.Certificate.SharedKeys.v34263, maskMove73), (EN.Certificate.SharedKeys.v34368, maskMove57)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-297039) 33554432, #[(⟨6, 763, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6894, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06497, maskMove25), (EN.Certificate.SharedKeys.v18528, maskMove82), (EN.Certificate.SharedKeys.v18752, maskMove30), (EN.Certificate.SharedKeys.v19566, maskMove60), (EN.Certificate.SharedKeys.v19775, maskMove31), (EN.Certificate.SharedKeys.v22769, maskMove75), (EN.Certificate.SharedKeys.v23027, maskMove32), (EN.Certificate.SharedKeys.v23294, maskMove61), (EN.Certificate.SharedKeys.v23386, maskMove33), (EN.Certificate.SharedKeys.v26185, maskMove83), (EN.Certificate.SharedKeys.v26349, maskMove38), (EN.Certificate.SharedKeys.v27027, maskMove64), (EN.Certificate.SharedKeys.v27147, maskMove39), (EN.Certificate.SharedKeys.v30535, maskMove77), (EN.Certificate.SharedKeys.v30602, maskMove40), (EN.Certificate.SharedKeys.v31035, maskMove65), (EN.Certificate.SharedKeys.v31114, maskMove41), (EN.Certificate.SharedKeys.v28493, maskMove84), (EN.Certificate.SharedKeys.v28614, maskMove46), (EN.Certificate.SharedKeys.v29154, maskMove68), (EN.Certificate.SharedKeys.v29298, maskMove47), (EN.Certificate.SharedKeys.v31423, maskMove79), (EN.Certificate.SharedKeys.v31489, maskMove48), (EN.Certificate.SharedKeys.v31787, maskMove69), (EN.Certificate.SharedKeys.v31865, maskMove49), (EN.Certificate.SharedKeys.v33393, maskMove85), (EN.Certificate.SharedKeys.v33471, maskMove54), (EN.Certificate.SharedKeys.v33952, maskMove72), (EN.Certificate.SharedKeys.v34003, maskMove55), (EN.Certificate.SharedKeys.v34081, maskMove81), (EN.Certificate.SharedKeys.v34172, maskMove56), (EN.Certificate.SharedKeys.v34263, maskMove73), (EN.Certificate.SharedKeys.v34368, maskMove57)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (216193) 67108864, #[(⟨6, 763, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39527, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06496, maskMove25), (EN.Certificate.SharedKeys.v21877, maskMove86), (EN.Certificate.SharedKeys.v22293, maskMove34), (EN.Certificate.SharedKeys.v24247, maskMove62), (EN.Certificate.SharedKeys.v24377, maskMove35), (EN.Certificate.SharedKeys.v25790, maskMove76), (EN.Certificate.SharedKeys.v25928, maskMove36), (EN.Certificate.SharedKeys.v26668, maskMove63), (EN.Certificate.SharedKeys.v26923, maskMove37), (EN.Certificate.SharedKeys.v26185, maskMove83), (EN.Certificate.SharedKeys.v26349, maskMove38), (EN.Certificate.SharedKeys.v27027, maskMove64), (EN.Certificate.SharedKeys.v27147, maskMove39), (EN.Certificate.SharedKeys.v30535, maskMove77), (EN.Certificate.SharedKeys.v30602, maskMove40), (EN.Certificate.SharedKeys.v31035, maskMove65), (EN.Certificate.SharedKeys.v31114, maskMove41), (EN.Certificate.SharedKeys.v32227, maskMove87), (EN.Certificate.SharedKeys.v32293, maskMove50), (EN.Certificate.SharedKeys.v32727, maskMove70), (EN.Certificate.SharedKeys.v32805, maskMove51), (EN.Certificate.SharedKeys.v33180, maskMove80), (EN.Certificate.SharedKeys.v33258, maskMove52), (EN.Certificate.SharedKeys.v33851, maskMove71), (EN.Certificate.SharedKeys.v33906, maskMove53), (EN.Certificate.SharedKeys.v33393, maskMove85), (EN.Certificate.SharedKeys.v33471, maskMove54), (EN.Certificate.SharedKeys.v33952, maskMove72), (EN.Certificate.SharedKeys.v34003, maskMove55), (EN.Certificate.SharedKeys.v34081, maskMove81), (EN.Certificate.SharedKeys.v34172, maskMove56), (EN.Certificate.SharedKeys.v34263, maskMove73), (EN.Certificate.SharedKeys.v34368, maskMove57)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-1919537) 33554432, #[(⟨6, 763, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42221, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06495, maskMove25), (EN.Certificate.SharedKeys.v24737, maskMove88), (EN.Certificate.SharedKeys.v25214, maskMove42), (EN.Certificate.SharedKeys.v24966, maskMove66), (EN.Certificate.SharedKeys.v25413, maskMove43), (EN.Certificate.SharedKeys.v27738, maskMove78), (EN.Certificate.SharedKeys.v28393, maskMove44), (EN.Certificate.SharedKeys.v27907, maskMove67), (EN.Certificate.SharedKeys.v29062, maskMove45), (EN.Certificate.SharedKeys.v28493, maskMove84), (EN.Certificate.SharedKeys.v28614, maskMove46), (EN.Certificate.SharedKeys.v29154, maskMove68), (EN.Certificate.SharedKeys.v29298, maskMove47), (EN.Certificate.SharedKeys.v31423, maskMove79), (EN.Certificate.SharedKeys.v31489, maskMove48), (EN.Certificate.SharedKeys.v31787, maskMove69), (EN.Certificate.SharedKeys.v31865, maskMove49), (EN.Certificate.SharedKeys.v32227, maskMove87), (EN.Certificate.SharedKeys.v32293, maskMove50), (EN.Certificate.SharedKeys.v32727, maskMove70), (EN.Certificate.SharedKeys.v32805, maskMove51), (EN.Certificate.SharedKeys.v33180, maskMove80), (EN.Certificate.SharedKeys.v33258, maskMove52), (EN.Certificate.SharedKeys.v33851, maskMove71), (EN.Certificate.SharedKeys.v33906, maskMove53), (EN.Certificate.SharedKeys.v33393, maskMove85), (EN.Certificate.SharedKeys.v33471, maskMove54), (EN.Certificate.SharedKeys.v33952, maskMove72), (EN.Certificate.SharedKeys.v34003, maskMove55), (EN.Certificate.SharedKeys.v34081, maskMove81), (EN.Certificate.SharedKeys.v34172, maskMove56), (EN.Certificate.SharedKeys.v34263, maskMove73), (EN.Certificate.SharedKeys.v34368, maskMove57)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 3 ⟨223, (1, 2), (1, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-60133) 16777216, #[(⟨5, 223, 4, 6, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 223, 4, 6, #[0, 0, 2, 0, 0]⟩, -1), (⟨6, 763, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 4, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 9, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7167, 9, 11, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03043, maskMove0), (EN.Certificate.SharedKeys.v06507, maskMove89), (EN.Certificate.SharedKeys.v08039, maskMove90), (EN.Certificate.SharedKeys.v10231, maskMove91), (EN.Certificate.SharedKeys.v10888, maskMove92), (EN.Certificate.SharedKeys.v12709, maskMove93), (EN.Certificate.SharedKeys.v13328, maskMove22), (EN.Certificate.SharedKeys.v13679, maskMove23), (EN.Certificate.SharedKeys.v14258, maskMove24), (EN.Certificate.SharedKeys.v10522, maskMove5), (EN.Certificate.SharedKeys.v11446, maskMove6), (EN.Certificate.SharedKeys.v13707, maskMove7), (EN.Certificate.SharedKeys.v14273, maskMove8), (EN.Certificate.SharedKeys.v14850, maskMove94), (EN.Certificate.SharedKeys.v15100, maskMove14), (EN.Certificate.SharedKeys.v15247, maskMove15), (EN.Certificate.SharedKeys.v15409, maskMove16)]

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
  replayPatternAt 3 ⟨223, (1, 2), (1, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-78087) 67108864, #[(⟨5, 223, 4, 6, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 223, 4, 6, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 703, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7071, 7, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 7, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 9, 11, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03052, maskMove0), (EN.Certificate.SharedKeys.v05806, maskMove95), (EN.Certificate.SharedKeys.v08032, maskMove96), (EN.Certificate.SharedKeys.v08039, maskMove90), (EN.Certificate.SharedKeys.v10888, maskMove92), (EN.Certificate.SharedKeys.v10188, maskMove97), (EN.Certificate.SharedKeys.v11437, maskMove20), (EN.Certificate.SharedKeys.v13328, maskMove22), (EN.Certificate.SharedKeys.v14258, maskMove24), (EN.Certificate.SharedKeys.v10195, maskMove2), (EN.Certificate.SharedKeys.v13336, maskMove4), (EN.Certificate.SharedKeys.v11446, maskMove6), (EN.Certificate.SharedKeys.v14273, maskMove8), (EN.Certificate.SharedKeys.v14640, maskMove98), (EN.Certificate.SharedKeys.v15078, maskMove12), (EN.Certificate.SharedKeys.v15100, maskMove14), (EN.Certificate.SharedKeys.v15409, maskMove16)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨223, (1, 2), (1, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-59771) 8388608, #[(⟨5, 223, 4, 6, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 223, 4, 6, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 763, 1, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1915, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 5, 7, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 9, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 7, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 9, 11, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03047, maskMove0), (EN.Certificate.SharedKeys.v06470, maskMove99), (EN.Certificate.SharedKeys.v08032, maskMove96), (EN.Certificate.SharedKeys.v10231, maskMove91), (EN.Certificate.SharedKeys.v10888, maskMove92), (EN.Certificate.SharedKeys.v10491, maskMove19), (EN.Certificate.SharedKeys.v11437, maskMove20), (EN.Certificate.SharedKeys.v13679, maskMove23), (EN.Certificate.SharedKeys.v14258, maskMove24), (EN.Certificate.SharedKeys.v12603, maskMove3), (EN.Certificate.SharedKeys.v13336, maskMove4), (EN.Certificate.SharedKeys.v13707, maskMove7), (EN.Certificate.SharedKeys.v14273, maskMove8), (EN.Certificate.SharedKeys.v14788, maskMove100), (EN.Certificate.SharedKeys.v15078, maskMove12), (EN.Certificate.SharedKeys.v15247, maskMove15), (EN.Certificate.SharedKeys.v15409, maskMove16)]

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
  replayPatternAt 3 ⟨223, (1, 2), (1, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-271427) 33554432, #[(⟨5, 223, 4, 6, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 223, 4, 6, #[0, 0, 1, 0, 1]⟩, -1), (⟨6, 1781, 2, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 5, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 5, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 4, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 7, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 9, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 7, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 9, 11, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03041, maskMove0), (EN.Certificate.SharedKeys.v08751, maskMove1), (EN.Certificate.SharedKeys.v10195, maskMove2), (EN.Certificate.SharedKeys.v12603, maskMove3), (EN.Certificate.SharedKeys.v13336, maskMove4), (EN.Certificate.SharedKeys.v10522, maskMove5), (EN.Certificate.SharedKeys.v11446, maskMove6), (EN.Certificate.SharedKeys.v13707, maskMove7), (EN.Certificate.SharedKeys.v14273, maskMove8), (EN.Certificate.SharedKeys.v13562, maskMove101), (EN.Certificate.SharedKeys.v14640, maskMove98), (EN.Certificate.SharedKeys.v14788, maskMove100), (EN.Certificate.SharedKeys.v15078, maskMove12), (EN.Certificate.SharedKeys.v14850, maskMove94), (EN.Certificate.SharedKeys.v15100, maskMove14), (EN.Certificate.SharedKeys.v15247, maskMove15), (EN.Certificate.SharedKeys.v15409, maskMove16)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨223, (1, 2), (1, 4), #[0, 0, 1, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-677277) 67108864, #[(⟨5, 223, 4, 6, #[0, 0, 1, 0, 0]⟩, 1), (⟨5, 223, 4, 6, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 1781, 9, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 2, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 6, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7101, 4, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 7, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7103, 7, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 9, 11, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 7103, 7, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 9, 11, #[0, 0, 0, 1, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03042, maskMove0), (EN.Certificate.SharedKeys.v08897, maskMove17), (EN.Certificate.SharedKeys.v10188, maskMove97), (EN.Certificate.SharedKeys.v10491, maskMove19), (EN.Certificate.SharedKeys.v11437, maskMove20), (EN.Certificate.SharedKeys.v12709, maskMove93), (EN.Certificate.SharedKeys.v13328, maskMove22), (EN.Certificate.SharedKeys.v13679, maskMove23), (EN.Certificate.SharedKeys.v14258, maskMove24), (EN.Certificate.SharedKeys.v13562, maskMove101), (EN.Certificate.SharedKeys.v14640, maskMove98), (EN.Certificate.SharedKeys.v14788, maskMove100), (EN.Certificate.SharedKeys.v15078, maskMove12), (EN.Certificate.SharedKeys.v14850, maskMove94), (EN.Certificate.SharedKeys.v15100, maskMove14), (EN.Certificate.SharedKeys.v15247, maskMove15), (EN.Certificate.SharedKeys.v15409, maskMove16)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-326339) 67108864, #[(⟨6, 763, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06507, maskMove25), (EN.Certificate.SharedKeys.v16593, maskMove26), (EN.Certificate.SharedKeys.v17366, maskMove27), (EN.Certificate.SharedKeys.v18684, maskMove28), (EN.Certificate.SharedKeys.v19680, maskMove29), (EN.Certificate.SharedKeys.v18753, maskMove30), (EN.Certificate.SharedKeys.v19776, maskMove31), (EN.Certificate.SharedKeys.v23028, maskMove32), (EN.Certificate.SharedKeys.v23388, maskMove33), (EN.Certificate.SharedKeys.v22297, maskMove34), (EN.Certificate.SharedKeys.v24379, maskMove35), (EN.Certificate.SharedKeys.v25927, maskMove36), (EN.Certificate.SharedKeys.v26926, maskMove37), (EN.Certificate.SharedKeys.v26352, maskMove38), (EN.Certificate.SharedKeys.v27150, maskMove39), (EN.Certificate.SharedKeys.v30603, maskMove40), (EN.Certificate.SharedKeys.v31115, maskMove41), (EN.Certificate.SharedKeys.v25216, maskMove42), (EN.Certificate.SharedKeys.v25415, maskMove43), (EN.Certificate.SharedKeys.v28396, maskMove44), (EN.Certificate.SharedKeys.v29065, maskMove45), (EN.Certificate.SharedKeys.v28617, maskMove46), (EN.Certificate.SharedKeys.v29301, maskMove47), (EN.Certificate.SharedKeys.v31490, maskMove48), (EN.Certificate.SharedKeys.v31866, maskMove49), (EN.Certificate.SharedKeys.v32294, maskMove50), (EN.Certificate.SharedKeys.v32806, maskMove51), (EN.Certificate.SharedKeys.v33259, maskMove52), (EN.Certificate.SharedKeys.v33907, maskMove53), (EN.Certificate.SharedKeys.v33472, maskMove54), (EN.Certificate.SharedKeys.v34004, maskMove55), (EN.Certificate.SharedKeys.v34173, maskMove56), (EN.Certificate.SharedKeys.v34369, maskMove57)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-1017367) 67108864, #[(⟨6, 763, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06506, maskMove25), (EN.Certificate.SharedKeys.v17007, maskMove58), (EN.Certificate.SharedKeys.v17366, maskMove27), (EN.Certificate.SharedKeys.v19480, maskMove59), (EN.Certificate.SharedKeys.v19680, maskMove29), (EN.Certificate.SharedKeys.v19567, maskMove60), (EN.Certificate.SharedKeys.v19776, maskMove31), (EN.Certificate.SharedKeys.v23295, maskMove61), (EN.Certificate.SharedKeys.v23388, maskMove33), (EN.Certificate.SharedKeys.v24250, maskMove62), (EN.Certificate.SharedKeys.v24379, maskMove35), (EN.Certificate.SharedKeys.v26671, maskMove63), (EN.Certificate.SharedKeys.v26926, maskMove37), (EN.Certificate.SharedKeys.v27030, maskMove64), (EN.Certificate.SharedKeys.v27150, maskMove39), (EN.Certificate.SharedKeys.v31039, maskMove65), (EN.Certificate.SharedKeys.v31115, maskMove41), (EN.Certificate.SharedKeys.v24974, maskMove66), (EN.Certificate.SharedKeys.v25415, maskMove43), (EN.Certificate.SharedKeys.v27917, maskMove67), (EN.Certificate.SharedKeys.v29065, maskMove45), (EN.Certificate.SharedKeys.v29157, maskMove68), (EN.Certificate.SharedKeys.v29301, maskMove47), (EN.Certificate.SharedKeys.v31791, maskMove69), (EN.Certificate.SharedKeys.v31866, maskMove49), (EN.Certificate.SharedKeys.v32728, maskMove70), (EN.Certificate.SharedKeys.v32806, maskMove51), (EN.Certificate.SharedKeys.v33852, maskMove71), (EN.Certificate.SharedKeys.v33907, maskMove53), (EN.Certificate.SharedKeys.v33953, maskMove72), (EN.Certificate.SharedKeys.v34004, maskMove55), (EN.Certificate.SharedKeys.v34264, maskMove73), (EN.Certificate.SharedKeys.v34369, maskMove57)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (4051) 67108864, #[(⟨6, 763, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6891, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06505, maskMove25), (EN.Certificate.SharedKeys.v18408, maskMove74), (EN.Certificate.SharedKeys.v18684, maskMove28), (EN.Certificate.SharedKeys.v19480, maskMove59), (EN.Certificate.SharedKeys.v19680, maskMove29), (EN.Certificate.SharedKeys.v22770, maskMove75), (EN.Certificate.SharedKeys.v23028, maskMove32), (EN.Certificate.SharedKeys.v23295, maskMove61), (EN.Certificate.SharedKeys.v23388, maskMove33), (EN.Certificate.SharedKeys.v25789, maskMove76), (EN.Certificate.SharedKeys.v25927, maskMove36), (EN.Certificate.SharedKeys.v26671, maskMove63), (EN.Certificate.SharedKeys.v26926, maskMove37), (EN.Certificate.SharedKeys.v30539, maskMove77), (EN.Certificate.SharedKeys.v30603, maskMove40), (EN.Certificate.SharedKeys.v31039, maskMove65), (EN.Certificate.SharedKeys.v31115, maskMove41), (EN.Certificate.SharedKeys.v27746, maskMove78), (EN.Certificate.SharedKeys.v28396, maskMove44), (EN.Certificate.SharedKeys.v27917, maskMove67), (EN.Certificate.SharedKeys.v29065, maskMove45), (EN.Certificate.SharedKeys.v31427, maskMove79), (EN.Certificate.SharedKeys.v31490, maskMove48), (EN.Certificate.SharedKeys.v31791, maskMove69), (EN.Certificate.SharedKeys.v31866, maskMove49), (EN.Certificate.SharedKeys.v33181, maskMove80), (EN.Certificate.SharedKeys.v33259, maskMove52), (EN.Certificate.SharedKeys.v33852, maskMove71), (EN.Certificate.SharedKeys.v33907, maskMove53), (EN.Certificate.SharedKeys.v34082, maskMove81), (EN.Certificate.SharedKeys.v34173, maskMove56), (EN.Certificate.SharedKeys.v34264, maskMove73), (EN.Certificate.SharedKeys.v34369, maskMove57)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07456
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows07472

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
  source := 133595
  destination := 6894
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 133627
  destination := 6909
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 134619
  destination := 7157
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 134651
  destination := 7165
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 149979
  destination := 39667
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 150011
  destination := 39675
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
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
  source := 657883
  destination := 43894
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 657915
  destination := 43901
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 658907
  destination := 44025
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 658939
  destination := 44027
  witness := ⟨#[0, 1, 4, 3, 5, 6, 2], #[0, 1, 6, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 674267
  destination := 48053
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 674299
  destination := 48055
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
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
  source := 1182171
  destination := 44473
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1182203
  destination := 44475
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1183195
  destination := 44537
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1183227
  destination := 44539
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1198555
  destination := 48565
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1198587
  destination := 48567
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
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
  source := 1706459
  destination := 48826
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1706491
  destination := 48827
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1707483
  destination := 48890
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1707515
  destination := 48891
  witness := ⟨#[0, 2, 4, 3, 5, 6, 1], #[0, 6, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1722843
  destination := 48892
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1722875
  destination := 48893
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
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
  source := 526811
  destination := 39527
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 526843
  destination := 39543
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 527835
  destination := 41959
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 527867
  destination := 41967
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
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
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 544219
  destination := 44011
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 544251
  destination := 44015
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1575387
  destination := 48694
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1575419
  destination := 48695
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1576411
  destination := 48758
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1576443
  destination := 48759
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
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
  source := 1592795
  destination := 48886
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1592827
  destination := 48887
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1051099
  destination := 42221
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1051131
  destination := 42423
  witness := ⟨#[0, 1, 3, 4, 6, 2, 5], #[0, 1, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1052123
  destination := 42235
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1052155
  destination := 42487
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1067483
  destination := 44403
  witness := ⟨#[2, 0, 1, 6, 5, 3, 4], #[1, 2, 0, 5, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1067515
  destination := 44471
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1068507
  destination := 44407
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1068539
  destination := 44535
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 3
  source := 223
  destination := 223
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 943
  destination := 763
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 959
  destination := 959
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 2991
  destination := 1915
  witness := ⟨#[2, 0, 1, 3, 4, 5], #[1, 2, 0, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 3007
  destination := 1919
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 9135
  destination := 1917
  witness := ⟨#[1, 0, 3, 2, 5, 4], #[1, 0, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 9151
  destination := 2015
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 11183
  destination := 6011
  witness := ⟨#[1, 0, 2, 3, 5, 4], #[1, 0, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 4
  source := 11199
  destination := 6015
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 17327
  destination := 5943
  witness := ⟨#[2, 0, 3, 4, 1, 5], #[1, 4, 0, 2, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 4
  source := 17343
  destination := 5951
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 4
  source := 19375
  destination := 6011
  witness := ⟨#[1, 2, 0, 5, 3, 4], #[2, 0, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 4
  source := 19391
  destination := 6015
  witness := ⟨#[0, 2, 1, 5, 4, 3], #[0, 2, 1, 5, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 25519
  destination := 7101
  witness := ⟨#[1, 0, 5, 2, 4, 3], #[1, 0, 3, 5, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 25535
  destination := 7103
  witness := ⟨#[0, 1, 4, 3, 5, 2], #[0, 1, 5, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 27567
  destination := 7166
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 27583
  destination := 7167
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 703
  destination := 703
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 2751
  destination := 959
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 8895
  destination := 1887
  witness := ⟨#[0, 1, 3, 2, 5, 4], #[0, 1, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 10943
  destination := 5951
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 17087
  destination := 1887
  witness := ⟨#[0, 3, 2, 4, 1, 5], #[0, 4, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 19135
  destination := 2015
  witness := ⟨#[0, 3, 1, 5, 2, 4], #[0, 2, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 4
  source := 25279
  destination := 7071
  witness := ⟨#[0, 4, 3, 2, 1, 5], #[0, 4, 3, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 27327
  destination := 7103
  witness := ⟨#[0, 4, 1, 5, 3, 2], #[0, 2, 5, 4, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 2735
  destination := 763
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 10927
  destination := 5943
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 19119
  destination := 1917
  witness := ⟨#[1, 3, 0, 5, 2, 4], #[2, 0, 4, 1, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 27311
  destination := 7101
  witness := ⟨#[1, 5, 0, 4, 2, 3], #[2, 0, 4, 5, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 8879
  destination := 1781
  witness := ⟨#[1, 2, 3, 0, 4, 5], #[3, 0, 1, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 25263
  destination := 6010
  witness := ⟨#[2, 4, 3, 1, 0, 5], #[4, 3, 0, 2, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 17071
  destination := 1781
  witness := ⟨#[1, 3, 2, 4, 0, 5], #[4, 0, 2, 1, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 2555
  destination := 2555
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 3579
  destination := 3067
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 18939
  destination := 6907
  witness := ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 19963
  destination := 7159
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 1198587
  destination := 48567
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 1199611
  destination := 48631
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 3547
  destination := 2927
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 19931
  destination := 7155
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 527835
  destination := 41959
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 658907
  destination := 44025
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 18907
  destination := 6891
  witness := ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 1067483
  destination := 44403
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-578511) 67108864, #[(⟨6, 763, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6894, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06504, maskMove0), (EN.Certificate.SharedKeys.v18525, maskMove1), (EN.Certificate.SharedKeys.v18753, maskMove2), (EN.Certificate.SharedKeys.v19567, maskMove3), (EN.Certificate.SharedKeys.v19776, maskMove4), (EN.Certificate.SharedKeys.v22770, maskMove5), (EN.Certificate.SharedKeys.v23028, maskMove6), (EN.Certificate.SharedKeys.v23295, maskMove7), (EN.Certificate.SharedKeys.v23388, maskMove8), (EN.Certificate.SharedKeys.v26184, maskMove9), (EN.Certificate.SharedKeys.v26352, maskMove10), (EN.Certificate.SharedKeys.v27030, maskMove11), (EN.Certificate.SharedKeys.v27150, maskMove12), (EN.Certificate.SharedKeys.v30539, maskMove13), (EN.Certificate.SharedKeys.v30603, maskMove14), (EN.Certificate.SharedKeys.v31039, maskMove15), (EN.Certificate.SharedKeys.v31115, maskMove16), (EN.Certificate.SharedKeys.v28496, maskMove17), (EN.Certificate.SharedKeys.v28617, maskMove18), (EN.Certificate.SharedKeys.v29157, maskMove19), (EN.Certificate.SharedKeys.v29301, maskMove20), (EN.Certificate.SharedKeys.v31427, maskMove21), (EN.Certificate.SharedKeys.v31490, maskMove22), (EN.Certificate.SharedKeys.v31791, maskMove23), (EN.Certificate.SharedKeys.v31866, maskMove24), (EN.Certificate.SharedKeys.v33394, maskMove25), (EN.Certificate.SharedKeys.v33472, maskMove26), (EN.Certificate.SharedKeys.v33953, maskMove27), (EN.Certificate.SharedKeys.v34004, maskMove28), (EN.Certificate.SharedKeys.v34082, maskMove29), (EN.Certificate.SharedKeys.v34173, maskMove30), (EN.Certificate.SharedKeys.v34264, maskMove31), (EN.Certificate.SharedKeys.v34369, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (432757) 33554432, #[(⟨6, 763, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39527, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06503, maskMove0), (EN.Certificate.SharedKeys.v21881, maskMove33), (EN.Certificate.SharedKeys.v22297, maskMove34), (EN.Certificate.SharedKeys.v24250, maskMove35), (EN.Certificate.SharedKeys.v24379, maskMove36), (EN.Certificate.SharedKeys.v25789, maskMove37), (EN.Certificate.SharedKeys.v25927, maskMove38), (EN.Certificate.SharedKeys.v26671, maskMove39), (EN.Certificate.SharedKeys.v26926, maskMove40), (EN.Certificate.SharedKeys.v26184, maskMove9), (EN.Certificate.SharedKeys.v26352, maskMove10), (EN.Certificate.SharedKeys.v27030, maskMove11), (EN.Certificate.SharedKeys.v27150, maskMove12), (EN.Certificate.SharedKeys.v30539, maskMove13), (EN.Certificate.SharedKeys.v30603, maskMove14), (EN.Certificate.SharedKeys.v31039, maskMove15), (EN.Certificate.SharedKeys.v31115, maskMove16), (EN.Certificate.SharedKeys.v32228, maskMove41), (EN.Certificate.SharedKeys.v32294, maskMove42), (EN.Certificate.SharedKeys.v32728, maskMove43), (EN.Certificate.SharedKeys.v32806, maskMove44), (EN.Certificate.SharedKeys.v33181, maskMove45), (EN.Certificate.SharedKeys.v33259, maskMove46), (EN.Certificate.SharedKeys.v33852, maskMove47), (EN.Certificate.SharedKeys.v33907, maskMove48), (EN.Certificate.SharedKeys.v33394, maskMove25), (EN.Certificate.SharedKeys.v33472, maskMove26), (EN.Certificate.SharedKeys.v33953, maskMove27), (EN.Certificate.SharedKeys.v34004, maskMove28), (EN.Certificate.SharedKeys.v34082, maskMove29), (EN.Certificate.SharedKeys.v34173, maskMove30), (EN.Certificate.SharedKeys.v34264, maskMove31), (EN.Certificate.SharedKeys.v34369, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-1261047) 67108864, #[(⟨6, 763, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42221, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06502, maskMove0), (EN.Certificate.SharedKeys.v24749, maskMove49), (EN.Certificate.SharedKeys.v25216, maskMove50), (EN.Certificate.SharedKeys.v24974, maskMove51), (EN.Certificate.SharedKeys.v25415, maskMove52), (EN.Certificate.SharedKeys.v27746, maskMove53), (EN.Certificate.SharedKeys.v28396, maskMove54), (EN.Certificate.SharedKeys.v27917, maskMove55), (EN.Certificate.SharedKeys.v29065, maskMove56), (EN.Certificate.SharedKeys.v28496, maskMove17), (EN.Certificate.SharedKeys.v28617, maskMove18), (EN.Certificate.SharedKeys.v29157, maskMove19), (EN.Certificate.SharedKeys.v29301, maskMove20), (EN.Certificate.SharedKeys.v31427, maskMove21), (EN.Certificate.SharedKeys.v31490, maskMove22), (EN.Certificate.SharedKeys.v31791, maskMove23), (EN.Certificate.SharedKeys.v31866, maskMove24), (EN.Certificate.SharedKeys.v32228, maskMove41), (EN.Certificate.SharedKeys.v32294, maskMove42), (EN.Certificate.SharedKeys.v32728, maskMove43), (EN.Certificate.SharedKeys.v32806, maskMove44), (EN.Certificate.SharedKeys.v33181, maskMove45), (EN.Certificate.SharedKeys.v33259, maskMove46), (EN.Certificate.SharedKeys.v33852, maskMove47), (EN.Certificate.SharedKeys.v33907, maskMove48), (EN.Certificate.SharedKeys.v33394, maskMove25), (EN.Certificate.SharedKeys.v33472, maskMove26), (EN.Certificate.SharedKeys.v33953, maskMove27), (EN.Certificate.SharedKeys.v34004, maskMove28), (EN.Certificate.SharedKeys.v34082, maskMove29), (EN.Certificate.SharedKeys.v34173, maskMove30), (EN.Certificate.SharedKeys.v34264, maskMove31), (EN.Certificate.SharedKeys.v34369, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 3 ⟨223, (1, 4), (1, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (515809) 67108864, #[(⟨5, 223, 6, 6, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 223, 6, 6, #[0, 2, 0, 0, 0]⟩, -1), (⟨6, 763, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6011, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6015, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7166, 11, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7167, 11, 11, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03069, maskMove57), (EN.Certificate.SharedKeys.v06514, maskMove58), (EN.Certificate.SharedKeys.v08046, maskMove59), (EN.Certificate.SharedKeys.v10253, maskMove60), (EN.Certificate.SharedKeys.v10922, maskMove61), (EN.Certificate.SharedKeys.v10585, maskMove62), (EN.Certificate.SharedKeys.v11459, maskMove63), (EN.Certificate.SharedKeys.v13775, maskMove64), (EN.Certificate.SharedKeys.v14286, maskMove65), (EN.Certificate.SharedKeys.v12592, maskMove66), (EN.Certificate.SharedKeys.v13367, maskMove67), (EN.Certificate.SharedKeys.v13806, maskMove68), (EN.Certificate.SharedKeys.v14318, maskMove69), (EN.Certificate.SharedKeys.v14786, maskMove70), (EN.Certificate.SharedKeys.v15107, maskMove71), (EN.Certificate.SharedKeys.v15254, maskMove72), (EN.Certificate.SharedKeys.v15416, maskMove73)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 3 ⟨223, (1, 4), (1, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (183605) 67108864, #[(⟨5, 223, 6, 6, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 223, 6, 6, #[1, 1, 0, 0, 0]⟩, -1), (⟨6, 703, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 7, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7071, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7103, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 11, 11, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03074, maskMove57), (EN.Certificate.SharedKeys.v05814, maskMove74), (EN.Certificate.SharedKeys.v08046, maskMove59), (EN.Certificate.SharedKeys.v08064, maskMove75), (EN.Certificate.SharedKeys.v10922, maskMove61), (EN.Certificate.SharedKeys.v10209, maskMove76), (EN.Certificate.SharedKeys.v11459, maskMove63), (EN.Certificate.SharedKeys.v13348, maskMove77), (EN.Certificate.SharedKeys.v14286, maskMove65), (EN.Certificate.SharedKeys.v10181, maskMove78), (EN.Certificate.SharedKeys.v13367, maskMove67), (EN.Certificate.SharedKeys.v11471, maskMove79), (EN.Certificate.SharedKeys.v14318, maskMove69), (EN.Certificate.SharedKeys.v14636, maskMove80), (EN.Certificate.SharedKeys.v15107, maskMove71), (EN.Certificate.SharedKeys.v15123, maskMove81), (EN.Certificate.SharedKeys.v15416, maskMove73)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨223, (1, 4), (1, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-1044761) 67108864, #[(⟨5, 223, 6, 6, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 223, 6, 6, #[0, 1, 1, 0, 0]⟩, -1), (⟨6, 763, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1915, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 959, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1919, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 11, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 11, 11, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03068, maskMove57), (EN.Certificate.SharedKeys.v06652, maskMove82), (EN.Certificate.SharedKeys.v08064, maskMove75), (EN.Certificate.SharedKeys.v10253, maskMove60), (EN.Certificate.SharedKeys.v10922, maskMove61), (EN.Certificate.SharedKeys.v12740, maskMove83), (EN.Certificate.SharedKeys.v13348, maskMove77), (EN.Certificate.SharedKeys.v13775, maskMove64), (EN.Certificate.SharedKeys.v14286, maskMove65), (EN.Certificate.SharedKeys.v10708, maskMove84), (EN.Certificate.SharedKeys.v11471, maskMove79), (EN.Certificate.SharedKeys.v13806, maskMove68), (EN.Certificate.SharedKeys.v14318, maskMove69), (EN.Certificate.SharedKeys.v14870, maskMove85), (EN.Certificate.SharedKeys.v15123, maskMove81), (EN.Certificate.SharedKeys.v15254, maskMove72), (EN.Certificate.SharedKeys.v15416, maskMove73)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 3 ⟨223, (1, 4), (1, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-548271) 33554432, #[(⟨5, 223, 6, 6, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 223, 6, 6, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 1781, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 2015, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5943, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6011, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6015, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 11, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 11, 11, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03067, maskMove57), (EN.Certificate.SharedKeys.v08905, maskMove86), (EN.Certificate.SharedKeys.v10209, maskMove76), (EN.Certificate.SharedKeys.v10585, maskMove62), (EN.Certificate.SharedKeys.v11459, maskMove63), (EN.Certificate.SharedKeys.v12740, maskMove83), (EN.Certificate.SharedKeys.v13348, maskMove77), (EN.Certificate.SharedKeys.v13775, maskMove64), (EN.Certificate.SharedKeys.v14286, maskMove65), (EN.Certificate.SharedKeys.v13521, maskMove87), (EN.Certificate.SharedKeys.v14636, maskMove80), (EN.Certificate.SharedKeys.v14786, maskMove70), (EN.Certificate.SharedKeys.v15107, maskMove71), (EN.Certificate.SharedKeys.v14870, maskMove85), (EN.Certificate.SharedKeys.v15123, maskMove81), (EN.Certificate.SharedKeys.v15254, maskMove72), (EN.Certificate.SharedKeys.v15416, maskMove73)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex3 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨223, (1, 4), (1, 4), #[0, 1, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-1719323) 67108864, #[(⟨5, 223, 6, 6, #[0, 1, 0, 0, 0]⟩, 1), (⟨5, 223, 6, 6, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 1781, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5943, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 6, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5951, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1917, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6011, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 2015, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 6015, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 6010, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7101, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 7071, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7103, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 7101, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 7166, 11, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 7103, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 7167, 11, 11, #[0, 0, 1, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v03066, maskMove57), (EN.Certificate.SharedKeys.v08715, maskMove88), (EN.Certificate.SharedKeys.v10181, maskMove78), (EN.Certificate.SharedKeys.v12592, maskMove66), (EN.Certificate.SharedKeys.v13367, maskMove67), (EN.Certificate.SharedKeys.v10708, maskMove84), (EN.Certificate.SharedKeys.v11471, maskMove79), (EN.Certificate.SharedKeys.v13806, maskMove68), (EN.Certificate.SharedKeys.v14318, maskMove69), (EN.Certificate.SharedKeys.v13521, maskMove87), (EN.Certificate.SharedKeys.v14636, maskMove80), (EN.Certificate.SharedKeys.v14786, maskMove70), (EN.Certificate.SharedKeys.v15107, maskMove71), (EN.Certificate.SharedKeys.v14870, maskMove85), (EN.Certificate.SharedKeys.v15123, maskMove81), (EN.Certificate.SharedKeys.v15254, maskMove72), (EN.Certificate.SharedKeys.v15416, maskMove73)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00223.vertex4 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-285405) 33554432, #[(⟨6, 763, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06514, maskMove0), (EN.Certificate.SharedKeys.v16594, maskMove89), (EN.Certificate.SharedKeys.v17367, maskMove90), (EN.Certificate.SharedKeys.v18688, maskMove91), (EN.Certificate.SharedKeys.v19690, maskMove92), (EN.Certificate.SharedKeys.v18763, maskMove2), (EN.Certificate.SharedKeys.v19778, maskMove4), (EN.Certificate.SharedKeys.v23040, maskMove6), (EN.Certificate.SharedKeys.v23390, maskMove8), (EN.Certificate.SharedKeys.v22271, maskMove34), (EN.Certificate.SharedKeys.v24381, maskMove36), (EN.Certificate.SharedKeys.v25931, maskMove38), (EN.Certificate.SharedKeys.v26938, maskMove40), (EN.Certificate.SharedKeys.v26337, maskMove10), (EN.Certificate.SharedKeys.v27151, maskMove12), (EN.Certificate.SharedKeys.v30604, maskMove14), (EN.Certificate.SharedKeys.v31116, maskMove16), (EN.Certificate.SharedKeys.v25217, maskMove50), (EN.Certificate.SharedKeys.v25422, maskMove52), (EN.Certificate.SharedKeys.v28405, maskMove54), (EN.Certificate.SharedKeys.v29073, maskMove56), (EN.Certificate.SharedKeys.v28626, maskMove18), (EN.Certificate.SharedKeys.v29311, maskMove20), (EN.Certificate.SharedKeys.v31491, maskMove93), (EN.Certificate.SharedKeys.v31867, maskMove94), (EN.Certificate.SharedKeys.v32295, maskMove42), (EN.Certificate.SharedKeys.v32807, maskMove44), (EN.Certificate.SharedKeys.v33260, maskMove46), (EN.Certificate.SharedKeys.v33908, maskMove48), (EN.Certificate.SharedKeys.v33473, maskMove26), (EN.Certificate.SharedKeys.v34005, maskMove28), (EN.Certificate.SharedKeys.v34174, maskMove30), (EN.Certificate.SharedKeys.v34370, maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-154643) 16777216, #[(⟨6, 763, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06513, maskMove0), (EN.Certificate.SharedKeys.v17008, maskMove95), (EN.Certificate.SharedKeys.v17367, maskMove90), (EN.Certificate.SharedKeys.v19481, maskMove96), (EN.Certificate.SharedKeys.v19690, maskMove92), (EN.Certificate.SharedKeys.v19569, maskMove3), (EN.Certificate.SharedKeys.v19778, maskMove4), (EN.Certificate.SharedKeys.v23297, maskMove7), (EN.Certificate.SharedKeys.v23390, maskMove8), (EN.Certificate.SharedKeys.v24243, maskMove97), (EN.Certificate.SharedKeys.v24381, maskMove36), (EN.Certificate.SharedKeys.v26673, maskMove39), (EN.Certificate.SharedKeys.v26938, maskMove40), (EN.Certificate.SharedKeys.v27021, maskMove98), (EN.Certificate.SharedKeys.v27151, maskMove12), (EN.Certificate.SharedKeys.v31040, maskMove15), (EN.Certificate.SharedKeys.v31116, maskMove16), (EN.Certificate.SharedKeys.v24980, maskMove51), (EN.Certificate.SharedKeys.v25422, maskMove52), (EN.Certificate.SharedKeys.v27924, maskMove55), (EN.Certificate.SharedKeys.v29073, maskMove56), (EN.Certificate.SharedKeys.v29167, maskMove19), (EN.Certificate.SharedKeys.v29311, maskMove20), (EN.Certificate.SharedKeys.v31802, maskMove23), (EN.Certificate.SharedKeys.v31867, maskMove94), (EN.Certificate.SharedKeys.v32729, maskMove43), (EN.Certificate.SharedKeys.v32807, maskMove44), (EN.Certificate.SharedKeys.v33853, maskMove47), (EN.Certificate.SharedKeys.v33908, maskMove48), (EN.Certificate.SharedKeys.v33954, maskMove27), (EN.Certificate.SharedKeys.v34005, maskMove28), (EN.Certificate.SharedKeys.v34265, maskMove31), (EN.Certificate.SharedKeys.v34370, maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-513227) 33554432, #[(⟨6, 763, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6891, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06512, maskMove0), (EN.Certificate.SharedKeys.v18419, maskMove99), (EN.Certificate.SharedKeys.v18688, maskMove91), (EN.Certificate.SharedKeys.v19481, maskMove96), (EN.Certificate.SharedKeys.v19690, maskMove92), (EN.Certificate.SharedKeys.v22773, maskMove5), (EN.Certificate.SharedKeys.v23040, maskMove6), (EN.Certificate.SharedKeys.v23297, maskMove7), (EN.Certificate.SharedKeys.v23390, maskMove8), (EN.Certificate.SharedKeys.v25802, maskMove37), (EN.Certificate.SharedKeys.v25931, maskMove38), (EN.Certificate.SharedKeys.v26673, maskMove39), (EN.Certificate.SharedKeys.v26938, maskMove40), (EN.Certificate.SharedKeys.v30540, maskMove13), (EN.Certificate.SharedKeys.v30604, maskMove14), (EN.Certificate.SharedKeys.v31040, maskMove15), (EN.Certificate.SharedKeys.v31116, maskMove16), (EN.Certificate.SharedKeys.v27753, maskMove100), (EN.Certificate.SharedKeys.v28405, maskMove54), (EN.Certificate.SharedKeys.v27924, maskMove55), (EN.Certificate.SharedKeys.v29073, maskMove56), (EN.Certificate.SharedKeys.v31437, maskMove21), (EN.Certificate.SharedKeys.v31491, maskMove93), (EN.Certificate.SharedKeys.v31802, maskMove23), (EN.Certificate.SharedKeys.v31867, maskMove94), (EN.Certificate.SharedKeys.v33182, maskMove45), (EN.Certificate.SharedKeys.v33260, maskMove46), (EN.Certificate.SharedKeys.v33853, maskMove47), (EN.Certificate.SharedKeys.v33908, maskMove48), (EN.Certificate.SharedKeys.v34083, maskMove29), (EN.Certificate.SharedKeys.v34174, maskMove30), (EN.Certificate.SharedKeys.v34265, maskMove31), (EN.Certificate.SharedKeys.v34370, maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-1527765) 67108864, #[(⟨6, 763, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6894, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39667, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06511, maskMove0), (EN.Certificate.SharedKeys.v18529, maskMove1), (EN.Certificate.SharedKeys.v18763, maskMove2), (EN.Certificate.SharedKeys.v19569, maskMove3), (EN.Certificate.SharedKeys.v19778, maskMove4), (EN.Certificate.SharedKeys.v22773, maskMove5), (EN.Certificate.SharedKeys.v23040, maskMove6), (EN.Certificate.SharedKeys.v23297, maskMove7), (EN.Certificate.SharedKeys.v23390, maskMove8), (EN.Certificate.SharedKeys.v26171, maskMove9), (EN.Certificate.SharedKeys.v26337, maskMove10), (EN.Certificate.SharedKeys.v27021, maskMove98), (EN.Certificate.SharedKeys.v27151, maskMove12), (EN.Certificate.SharedKeys.v30540, maskMove13), (EN.Certificate.SharedKeys.v30604, maskMove14), (EN.Certificate.SharedKeys.v31040, maskMove15), (EN.Certificate.SharedKeys.v31116, maskMove16), (EN.Certificate.SharedKeys.v28505, maskMove17), (EN.Certificate.SharedKeys.v28626, maskMove18), (EN.Certificate.SharedKeys.v29167, maskMove19), (EN.Certificate.SharedKeys.v29311, maskMove20), (EN.Certificate.SharedKeys.v31437, maskMove21), (EN.Certificate.SharedKeys.v31491, maskMove93), (EN.Certificate.SharedKeys.v31802, maskMove23), (EN.Certificate.SharedKeys.v31867, maskMove94), (EN.Certificate.SharedKeys.v33395, maskMove25), (EN.Certificate.SharedKeys.v33473, maskMove26), (EN.Certificate.SharedKeys.v33954, maskMove27), (EN.Certificate.SharedKeys.v34005, maskMove28), (EN.Certificate.SharedKeys.v34083, maskMove29), (EN.Certificate.SharedKeys.v34174, maskMove30), (EN.Certificate.SharedKeys.v34265, maskMove31), (EN.Certificate.SharedKeys.v34370, maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-1298255) 67108864, #[(⟨6, 763, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39527, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43879, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43894, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48053, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06510, maskMove0), (EN.Certificate.SharedKeys.v21858, maskMove33), (EN.Certificate.SharedKeys.v22271, maskMove34), (EN.Certificate.SharedKeys.v24243, maskMove97), (EN.Certificate.SharedKeys.v24381, maskMove36), (EN.Certificate.SharedKeys.v25802, maskMove37), (EN.Certificate.SharedKeys.v25931, maskMove38), (EN.Certificate.SharedKeys.v26673, maskMove39), (EN.Certificate.SharedKeys.v26938, maskMove40), (EN.Certificate.SharedKeys.v26171, maskMove9), (EN.Certificate.SharedKeys.v26337, maskMove10), (EN.Certificate.SharedKeys.v27021, maskMove98), (EN.Certificate.SharedKeys.v27151, maskMove12), (EN.Certificate.SharedKeys.v30540, maskMove13), (EN.Certificate.SharedKeys.v30604, maskMove14), (EN.Certificate.SharedKeys.v31040, maskMove15), (EN.Certificate.SharedKeys.v31116, maskMove16), (EN.Certificate.SharedKeys.v32229, maskMove41), (EN.Certificate.SharedKeys.v32295, maskMove42), (EN.Certificate.SharedKeys.v32729, maskMove43), (EN.Certificate.SharedKeys.v32807, maskMove44), (EN.Certificate.SharedKeys.v33182, maskMove45), (EN.Certificate.SharedKeys.v33260, maskMove46), (EN.Certificate.SharedKeys.v33853, maskMove47), (EN.Certificate.SharedKeys.v33908, maskMove48), (EN.Certificate.SharedKeys.v33395, maskMove25), (EN.Certificate.SharedKeys.v33473, maskMove26), (EN.Certificate.SharedKeys.v33954, maskMove27), (EN.Certificate.SharedKeys.v34005, maskMove28), (EN.Certificate.SharedKeys.v34083, maskMove29), (EN.Certificate.SharedKeys.v34174, maskMove30), (EN.Certificate.SharedKeys.v34265, maskMove31), (EN.Certificate.SharedKeys.v34370, maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex4 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-558545) 33554432, #[(⟨6, 763, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 42221, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44403, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48694, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48822, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48826, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48892, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06509, maskMove0), (EN.Certificate.SharedKeys.v24750, maskMove49), (EN.Certificate.SharedKeys.v25217, maskMove50), (EN.Certificate.SharedKeys.v24980, maskMove51), (EN.Certificate.SharedKeys.v25422, maskMove52), (EN.Certificate.SharedKeys.v27753, maskMove100), (EN.Certificate.SharedKeys.v28405, maskMove54), (EN.Certificate.SharedKeys.v27924, maskMove55), (EN.Certificate.SharedKeys.v29073, maskMove56), (EN.Certificate.SharedKeys.v28505, maskMove17), (EN.Certificate.SharedKeys.v28626, maskMove18), (EN.Certificate.SharedKeys.v29167, maskMove19), (EN.Certificate.SharedKeys.v29311, maskMove20), (EN.Certificate.SharedKeys.v31437, maskMove21), (EN.Certificate.SharedKeys.v31491, maskMove93), (EN.Certificate.SharedKeys.v31802, maskMove23), (EN.Certificate.SharedKeys.v31867, maskMove94), (EN.Certificate.SharedKeys.v32229, maskMove41), (EN.Certificate.SharedKeys.v32295, maskMove42), (EN.Certificate.SharedKeys.v32729, maskMove43), (EN.Certificate.SharedKeys.v32807, maskMove44), (EN.Certificate.SharedKeys.v33182, maskMove45), (EN.Certificate.SharedKeys.v33260, maskMove46), (EN.Certificate.SharedKeys.v33853, maskMove47), (EN.Certificate.SharedKeys.v33908, maskMove48), (EN.Certificate.SharedKeys.v33395, maskMove25), (EN.Certificate.SharedKeys.v33473, maskMove26), (EN.Certificate.SharedKeys.v33954, maskMove27), (EN.Certificate.SharedKeys.v34005, maskMove28), (EN.Certificate.SharedKeys.v34083, maskMove29), (EN.Certificate.SharedKeys.v34174, maskMove30), (EN.Certificate.SharedKeys.v34265, maskMove31), (EN.Certificate.SharedKeys.v34370, maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex5 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-1507543) 67108864, #[(⟨6, 763, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2555, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6907, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6909, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39543, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43887, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43901, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44475, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48567, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48695, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48827, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06521, maskMove0), (EN.Certificate.SharedKeys.v16595, maskMove89), (EN.Certificate.SharedKeys.v17369, maskMove90), (EN.Certificate.SharedKeys.v18690, maskMove91), (EN.Certificate.SharedKeys.v19691, maskMove92), (EN.Certificate.SharedKeys.v18764, maskMove2), (EN.Certificate.SharedKeys.v19779, maskMove4), (EN.Certificate.SharedKeys.v23041, maskMove6), (EN.Certificate.SharedKeys.v23391, maskMove8), (EN.Certificate.SharedKeys.v22275, maskMove34), (EN.Certificate.SharedKeys.v24383, maskMove36), (EN.Certificate.SharedKeys.v25933, maskMove38), (EN.Certificate.SharedKeys.v26939, maskMove40), (EN.Certificate.SharedKeys.v26339, maskMove10), (EN.Certificate.SharedKeys.v27152, maskMove12), (EN.Certificate.SharedKeys.v30605, maskMove14), (EN.Certificate.SharedKeys.v31117, maskMove16), (EN.Certificate.SharedKeys.v25204, maskMove50), (EN.Certificate.SharedKeys.v25417, maskMove52), (EN.Certificate.SharedKeys.v28398, maskMove54), (EN.Certificate.SharedKeys.v29067, maskMove56), (EN.Certificate.SharedKeys.v28619, maskMove18), (EN.Certificate.SharedKeys.v29303, maskMove20), (EN.Certificate.SharedKeys.v31492, maskMove22), (EN.Certificate.SharedKeys.v31868, maskMove24), (EN.Certificate.SharedKeys.v32296, maskMove42), (EN.Certificate.SharedKeys.v32808, maskMove44), (EN.Certificate.SharedKeys.v33261, maskMove46), (EN.Certificate.SharedKeys.v33909, maskMove48), (EN.Certificate.SharedKeys.v33474, maskMove26), (EN.Certificate.SharedKeys.v34006, maskMove28), (EN.Certificate.SharedKeys.v34175, maskMove30), (EN.Certificate.SharedKeys.v34371, maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨763, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-1217887) 67108864, #[(⟨6, 763, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 763, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2927, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3067, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7159, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39927, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41959, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41967, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44015, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44025, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48119, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42235, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42487, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44407, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44537, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44539, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48631, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48886, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48890, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06520, maskMove0), (EN.Certificate.SharedKeys.v17009, maskMove95), (EN.Certificate.SharedKeys.v17369, maskMove90), (EN.Certificate.SharedKeys.v19482, maskMove96), (EN.Certificate.SharedKeys.v19691, maskMove92), (EN.Certificate.SharedKeys.v19570, maskMove3), (EN.Certificate.SharedKeys.v19779, maskMove4), (EN.Certificate.SharedKeys.v23298, maskMove7), (EN.Certificate.SharedKeys.v23391, maskMove8), (EN.Certificate.SharedKeys.v24245, maskMove97), (EN.Certificate.SharedKeys.v24383, maskMove36), (EN.Certificate.SharedKeys.v26674, maskMove39), (EN.Certificate.SharedKeys.v26939, maskMove40), (EN.Certificate.SharedKeys.v27023, maskMove98), (EN.Certificate.SharedKeys.v27152, maskMove12), (EN.Certificate.SharedKeys.v31041, maskMove15), (EN.Certificate.SharedKeys.v31117, maskMove16), (EN.Certificate.SharedKeys.v24977, maskMove51), (EN.Certificate.SharedKeys.v25417, maskMove52), (EN.Certificate.SharedKeys.v27920, maskMove55), (EN.Certificate.SharedKeys.v29067, maskMove56), (EN.Certificate.SharedKeys.v29159, maskMove19), (EN.Certificate.SharedKeys.v29303, maskMove20), (EN.Certificate.SharedKeys.v31793, maskMove23), (EN.Certificate.SharedKeys.v31868, maskMove24), (EN.Certificate.SharedKeys.v32730, maskMove43), (EN.Certificate.SharedKeys.v32808, maskMove44), (EN.Certificate.SharedKeys.v33854, maskMove47), (EN.Certificate.SharedKeys.v33909, maskMove48), (EN.Certificate.SharedKeys.v33955, maskMove27), (EN.Certificate.SharedKeys.v34006, maskMove28), (EN.Certificate.SharedKeys.v34266, maskMove31), (EN.Certificate.SharedKeys.v34371, maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00763.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows07472
end
