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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P006
public import ENReplay.Keys.P010
public import ENReplay.Keys.P012
public import ENReplay.Keys.P014
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P026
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
public import ENReplay.Keys.P050
public import ENReplay.Keys.P051
public import ENReplay.Keys.P052
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows06912

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 4
  source := 761
  destination := 761
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 5
  source := 1051097
  destination := 41954
  witness := ⟨#[2, 1, 3, 4, 5, 0, 6], #[5, 1, 0, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 1051129
  destination := 42419
  witness := ⟨#[0, 1, 3, 4, 6, 2, 5], #[0, 1, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 1052121
  destination := 42109
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 1052153
  destination := 42423
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 1067481
  destination := 44339
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 1067513
  destination := 44467
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 1068505
  destination := 44343
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 1068537
  destination := 44471
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 1182169
  destination := 44339
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 1182201
  destination := 44467
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 1183193
  destination := 44343
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 1183225
  destination := 44471
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 1198553
  destination := 48561
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 1198585
  destination := 48563
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 1199577
  destination := 48625
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 1199609
  destination := 48627
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1575385
  destination := 48690
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1575417
  destination := 48691
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1576409
  destination := 48754
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1576441
  destination := 48755
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1591769
  destination := 48756
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1591801
  destination := 48757
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1592793
  destination := 48758
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1592825
  destination := 48759
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1706457
  destination := 48756
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1706489
  destination := 48757
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1707481
  destination := 48758
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1707513
  destination := 48759
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1722841
  destination := 48764
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1722873
  destination := 48765
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1723865
  destination := 48766
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1723897
  destination := 48767
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 3
  source := 207
  destination := 207
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 4
  source := 8847
  destination := 761
  witness := ⟨#[1, 2, 4, 0, 3, 5], #[3, 0, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 4
  source := 8863
  destination := 927
  witness := ⟨#[0, 2, 4, 1, 3, 5], #[0, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 4
  source := 9103
  destination := 1883
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 4
  source := 9119
  destination := 1887
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 4
  source := 10895
  destination := 5911
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 4
  source := 10911
  destination := 5919
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 4
  source := 11151
  destination := 5949
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 4
  source := 11167
  destination := 5951
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 4
  source := 25231
  destination := 1883
  witness := ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 4
  source := 25247
  destination := 1887
  witness := ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 4
  source := 25487
  destination := 5949
  witness := ⟨#[0, 3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 4
  source := 25503
  destination := 5951
  witness := ⟨#[0, 3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 4
  source := 27279
  destination := 5949
  witness := ⟨#[0, 5, 3, 4, 1, 2], #[0, 4, 5, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 4
  source := 27295
  destination := 5951
  witness := ⟨#[0, 5, 3, 4, 1, 2], #[0, 4, 5, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 4
  source := 27535
  destination := 6654
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 4
  source := 27551
  destination := 6655
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 4
  source := 671
  destination := 671
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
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
  source := 17055
  destination := 927
  witness := ⟨#[0, 4, 2, 3, 1, 5], #[0, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 4
  source := 17311
  destination := 5919
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 4
  source := 19103
  destination := 1887
  witness := ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 4
  source := 19359
  destination := 5951
  witness := ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 4
  source := 911
  destination := 761
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 4
  source := 2959
  destination := 1883
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 4
  source := 17295
  destination := 5911
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 4
  source := 19343
  destination := 5949
  witness := ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 4
  source := 17039
  destination := 761
  witness := ⟨#[1, 4, 2, 3, 0, 5], #[4, 0, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 19087
  destination := 1883
  witness := ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 4
  source := 2703
  destination := 761
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 2553
  destination := 2553
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 3577
  destination := 3065
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 18937
  destination := 6905
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 19961
  destination := 7157
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 133625
  destination := 6905
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 134649
  destination := 7157
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 150009
  destination := 39673
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 151033
  destination := 39923
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 526841
  destination := 39539
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 527865
  destination := 41965
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 543225
  destination := 43885
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 544249
  destination := 44013
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 657913
  destination := 43885
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 658937
  destination := 44013
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 674297
  destination := 48051
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 675321
  destination := 48115
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 5
  source := 1051129
  destination := 42419
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 5
  source := 1067513
  destination := 44467
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 5
  source := 1182201
  destination := 44467
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 5
  source := 1198585
  destination := 48563
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 5
  source := 1199609
  destination := 48627
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 5
  source := 3545
  destination := 2863
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 5
  source := 19929
  destination := 7153
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 5
  source := 134617
  destination := 7153
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 5
  source := 151001
  destination := 39921
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 5
  source := 527833
  destination := 41955
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 5
  source := 544217
  destination := 44009
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 5
  source := 658905
  destination := 44009
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 5
  source := 675289
  destination := 48113
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 5
  source := 18905
  destination := 6890
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 5
  source := 149977
  destination := 39665
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 5
  source := 543193
  destination := 43878
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 674265
  destination := 48049
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 5
  source := 1067481
  destination := 44339
  witness := ⟨#[2, 0, 1, 6, 5, 3, 4], #[1, 2, 0, 5, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 5
  source := 133593
  destination := 6890
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 5
  source := 657881
  destination := 43878
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 5
  source := 526809
  destination := 39523
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 5
  source := 1575385
  destination := 48690
  witness := ⟨#[5, 2, 3, 4, 0, 1, 6], #[4, 5, 1, 2, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 3
  source := 207
  destination := 207
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-73865) 33554432, #[(⟨6, 761, 3, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 41954, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42419, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44467, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44343, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44471, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48561, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48764, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06113, maskMove0), (EN.Certificate.SharedKeys.v24151, maskMove1), (EN.Certificate.SharedKeys.v25144, maskMove2), (EN.Certificate.SharedKeys.v24590, maskMove3), (EN.Certificate.SharedKeys.v25229, maskMove4), (EN.Certificate.SharedKeys.v27436, maskMove5), (EN.Certificate.SharedKeys.v28297, maskMove6), (EN.Certificate.SharedKeys.v27596, maskMove7), (EN.Certificate.SharedKeys.v28419, maskMove8), (EN.Certificate.SharedKeys.v27436, maskMove9), (EN.Certificate.SharedKeys.v28297, maskMove10), (EN.Certificate.SharedKeys.v27596, maskMove11), (EN.Certificate.SharedKeys.v28419, maskMove12), (EN.Certificate.SharedKeys.v31319, maskMove13), (EN.Certificate.SharedKeys.v31359, maskMove14), (EN.Certificate.SharedKeys.v31660, maskMove15), (EN.Certificate.SharedKeys.v31709, maskMove16), (EN.Certificate.SharedKeys.v32066, maskMove17), (EN.Certificate.SharedKeys.v32100, maskMove18), (EN.Certificate.SharedKeys.v32534, maskMove19), (EN.Certificate.SharedKeys.v32569, maskMove20), (EN.Certificate.SharedKeys.v32622, maskMove21), (EN.Certificate.SharedKeys.v32688, maskMove22), (EN.Certificate.SharedKeys.v32754, maskMove23), (EN.Certificate.SharedKeys.v32832, maskMove24), (EN.Certificate.SharedKeys.v32622, maskMove25), (EN.Certificate.SharedKeys.v32688, maskMove26), (EN.Certificate.SharedKeys.v32754, maskMove27), (EN.Certificate.SharedKeys.v32832, maskMove28), (EN.Certificate.SharedKeys.v32885, maskMove29), (EN.Certificate.SharedKeys.v32943, maskMove30), (EN.Certificate.SharedKeys.v33001, maskMove31), (EN.Certificate.SharedKeys.v33070, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex5 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-1127655) 33554432, #[(⟨5, 207, 0, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 207, 0, 7, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 761, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5919, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6654, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6655, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02482, maskMove33), (EN.Certificate.SharedKeys.v06124, maskMove34), (EN.Certificate.SharedKeys.v07348, maskMove35), (EN.Certificate.SharedKeys.v09663, maskMove36), (EN.Certificate.SharedKeys.v10109, maskMove37), (EN.Certificate.SharedKeys.v12362, maskMove38), (EN.Certificate.SharedKeys.v12468, maskMove39), (EN.Certificate.SharedKeys.v12870, maskMove40), (EN.Certificate.SharedKeys.v13185, maskMove41), (EN.Certificate.SharedKeys.v09690, maskMove42), (EN.Certificate.SharedKeys.v10162, maskMove43), (EN.Certificate.SharedKeys.v12906, maskMove44), (EN.Certificate.SharedKeys.v13265, maskMove45), (EN.Certificate.SharedKeys.v12956, maskMove46), (EN.Certificate.SharedKeys.v13315, maskMove47), (EN.Certificate.SharedKeys.v14528, maskMove48), (EN.Certificate.SharedKeys.v14589, maskMove49)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex3 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-1282103) 67108864, #[(⟨5, 207, 0, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 207, 0, 7, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 671, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 927, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5919, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02490, maskMove33), (EN.Certificate.SharedKeys.v04883, maskMove50), (EN.Certificate.SharedKeys.v07322, maskMove51), (EN.Certificate.SharedKeys.v07345, maskMove52), (EN.Certificate.SharedKeys.v10107, maskMove53), (EN.Certificate.SharedKeys.v07348, maskMove35), (EN.Certificate.SharedKeys.v10109, maskMove37), (EN.Certificate.SharedKeys.v12468, maskMove39), (EN.Certificate.SharedKeys.v13185, maskMove41), (EN.Certificate.SharedKeys.v07382, maskMove54), (EN.Certificate.SharedKeys.v12482, maskMove55), (EN.Certificate.SharedKeys.v10158, maskMove56), (EN.Certificate.SharedKeys.v13261, maskMove57), (EN.Certificate.SharedKeys.v10162, maskMove43), (EN.Certificate.SharedKeys.v13265, maskMove45), (EN.Certificate.SharedKeys.v13315, maskMove47), (EN.Certificate.SharedKeys.v14589, maskMove49)]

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
  replayPatternAt 3 ⟨207, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-277421) 33554432, #[(⟨5, 207, 0, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 207, 0, 7, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 761, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02486, maskMove33), (EN.Certificate.SharedKeys.v06103, maskMove58), (EN.Certificate.SharedKeys.v07322, maskMove51), (EN.Certificate.SharedKeys.v09661, maskMove59), (EN.Certificate.SharedKeys.v10107, maskMove53), (EN.Certificate.SharedKeys.v09663, maskMove36), (EN.Certificate.SharedKeys.v10109, maskMove37), (EN.Certificate.SharedKeys.v12870, maskMove40), (EN.Certificate.SharedKeys.v13185, maskMove41), (EN.Certificate.SharedKeys.v12384, maskMove60), (EN.Certificate.SharedKeys.v12482, maskMove55), (EN.Certificate.SharedKeys.v12902, maskMove61), (EN.Certificate.SharedKeys.v13261, maskMove57), (EN.Certificate.SharedKeys.v12906, maskMove44), (EN.Certificate.SharedKeys.v13265, maskMove45), (EN.Certificate.SharedKeys.v14528, maskMove48), (EN.Certificate.SharedKeys.v14589, maskMove49)]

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
  replayPatternAt 3 ⟨207, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-1539273) 67108864, #[(⟨5, 207, 0, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 207, 0, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 761, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02481, maskMove33), (EN.Certificate.SharedKeys.v06198, maskMove62), (EN.Certificate.SharedKeys.v07382, maskMove54), (EN.Certificate.SharedKeys.v12384, maskMove60), (EN.Certificate.SharedKeys.v12482, maskMove55), (EN.Certificate.SharedKeys.v09686, maskMove63), (EN.Certificate.SharedKeys.v10158, maskMove56), (EN.Certificate.SharedKeys.v12902, maskMove61), (EN.Certificate.SharedKeys.v13261, maskMove57), (EN.Certificate.SharedKeys.v09690, maskMove42), (EN.Certificate.SharedKeys.v10162, maskMove43), (EN.Certificate.SharedKeys.v12906, maskMove44), (EN.Certificate.SharedKeys.v13265, maskMove45), (EN.Certificate.SharedKeys.v12956, maskMove46), (EN.Certificate.SharedKeys.v13315, maskMove47), (EN.Certificate.SharedKeys.v14528, maskMove48), (EN.Certificate.SharedKeys.v14589, maskMove49)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex4 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (2, 3), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-1369365) 67108864, #[(⟨5, 207, 0, 7, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 207, 0, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 761, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5911, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 927, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5919, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 0, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1883, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 4, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 2, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02483, maskMove33), (EN.Certificate.SharedKeys.v06120, maskMove64), (EN.Certificate.SharedKeys.v07345, maskMove52), (EN.Certificate.SharedKeys.v09661, maskMove59), (EN.Certificate.SharedKeys.v10107, maskMove53), (EN.Certificate.SharedKeys.v12362, maskMove38), (EN.Certificate.SharedKeys.v12468, maskMove39), (EN.Certificate.SharedKeys.v12870, maskMove40), (EN.Certificate.SharedKeys.v13185, maskMove41), (EN.Certificate.SharedKeys.v09686, maskMove63), (EN.Certificate.SharedKeys.v10158, maskMove56), (EN.Certificate.SharedKeys.v12902, maskMove61), (EN.Certificate.SharedKeys.v13261, maskMove57), (EN.Certificate.SharedKeys.v12956, maskMove46), (EN.Certificate.SharedKeys.v13315, maskMove47), (EN.Certificate.SharedKeys.v14528, maskMove48), (EN.Certificate.SharedKeys.v14589, maskMove49)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-2839701) 67108864, #[(⟨6, 761, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 3, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42419, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06124, maskMove0), (EN.Certificate.SharedKeys.v16535, maskMove65), (EN.Certificate.SharedKeys.v17305, maskMove66), (EN.Certificate.SharedKeys.v18652, maskMove67), (EN.Certificate.SharedKeys.v19571, maskMove68), (EN.Certificate.SharedKeys.v18653, maskMove69), (EN.Certificate.SharedKeys.v19573, maskMove70), (EN.Certificate.SharedKeys.v22933, maskMove71), (EN.Certificate.SharedKeys.v23300, maskMove72), (EN.Certificate.SharedKeys.v22114, maskMove73), (EN.Certificate.SharedKeys.v24303, maskMove74), (EN.Certificate.SharedKeys.v25886, maskMove75), (EN.Certificate.SharedKeys.v26796, maskMove76), (EN.Certificate.SharedKeys.v25888, maskMove77), (EN.Certificate.SharedKeys.v26799, maskMove78), (EN.Certificate.SharedKeys.v30467, maskMove79), (EN.Certificate.SharedKeys.v30952, maskMove80), (EN.Certificate.SharedKeys.v25146, maskMove81), (EN.Certificate.SharedKeys.v25207, maskMove4), (EN.Certificate.SharedKeys.v28292, maskMove82), (EN.Certificate.SharedKeys.v28384, maskMove8), (EN.Certificate.SharedKeys.v28299, maskMove83), (EN.Certificate.SharedKeys.v28401, maskMove12), (EN.Certificate.SharedKeys.v31362, maskMove84), (EN.Certificate.SharedKeys.v31713, maskMove85), (EN.Certificate.SharedKeys.v32103, maskMove18), (EN.Certificate.SharedKeys.v32572, maskMove20), (EN.Certificate.SharedKeys.v32689, maskMove22), (EN.Certificate.SharedKeys.v32833, maskMove24), (EN.Certificate.SharedKeys.v32690, maskMove26), (EN.Certificate.SharedKeys.v32834, maskMove28), (EN.Certificate.SharedKeys.v32944, maskMove30), (EN.Certificate.SharedKeys.v33071, maskMove32)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-660667) 33554432, #[(⟨6, 761, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06123, maskMove0), (EN.Certificate.SharedKeys.v16755, maskMove86), (EN.Certificate.SharedKeys.v17305, maskMove66), (EN.Certificate.SharedKeys.v19413, maskMove87), (EN.Certificate.SharedKeys.v19571, maskMove68), (EN.Certificate.SharedKeys.v19414, maskMove88), (EN.Certificate.SharedKeys.v19573, maskMove70), (EN.Certificate.SharedKeys.v23225, maskMove89), (EN.Certificate.SharedKeys.v23300, maskMove72), (EN.Certificate.SharedKeys.v24186, maskMove90), (EN.Certificate.SharedKeys.v24303, maskMove74), (EN.Certificate.SharedKeys.v26554, maskMove91), (EN.Certificate.SharedKeys.v26796, maskMove76), (EN.Certificate.SharedKeys.v26557, maskMove92), (EN.Certificate.SharedKeys.v26799, maskMove78), (EN.Certificate.SharedKeys.v30903, maskMove93), (EN.Certificate.SharedKeys.v30952, maskMove80), (EN.Certificate.SharedKeys.v24575, maskMove3), (EN.Certificate.SharedKeys.v25207, maskMove4), (EN.Certificate.SharedKeys.v27570, maskMove7), (EN.Certificate.SharedKeys.v28384, maskMove8), (EN.Certificate.SharedKeys.v27585, maskMove11), (EN.Certificate.SharedKeys.v28401, maskMove12), (EN.Certificate.SharedKeys.v31669, maskMove15), (EN.Certificate.SharedKeys.v31713, maskMove85), (EN.Certificate.SharedKeys.v32537, maskMove19), (EN.Certificate.SharedKeys.v32572, maskMove20), (EN.Certificate.SharedKeys.v32755, maskMove23), (EN.Certificate.SharedKeys.v32833, maskMove24), (EN.Certificate.SharedKeys.v32756, maskMove27), (EN.Certificate.SharedKeys.v32834, maskMove28), (EN.Certificate.SharedKeys.v33002, maskMove31), (EN.Certificate.SharedKeys.v33071, maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-91911) 16777216, #[(⟨6, 761, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 3, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6890, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06122, maskMove0), (EN.Certificate.SharedKeys.v18390, maskMove94), (EN.Certificate.SharedKeys.v18652, maskMove67), (EN.Certificate.SharedKeys.v19413, maskMove87), (EN.Certificate.SharedKeys.v19571, maskMove68), (EN.Certificate.SharedKeys.v22687, maskMove95), (EN.Certificate.SharedKeys.v22933, maskMove71), (EN.Certificate.SharedKeys.v23225, maskMove89), (EN.Certificate.SharedKeys.v23300, maskMove72), (EN.Certificate.SharedKeys.v25749, maskMove96), (EN.Certificate.SharedKeys.v25886, maskMove75), (EN.Certificate.SharedKeys.v26554, maskMove91), (EN.Certificate.SharedKeys.v26796, maskMove76), (EN.Certificate.SharedKeys.v30427, maskMove97), (EN.Certificate.SharedKeys.v30467, maskMove79), (EN.Certificate.SharedKeys.v30903, maskMove93), (EN.Certificate.SharedKeys.v30952, maskMove80), (EN.Certificate.SharedKeys.v27426, maskMove98), (EN.Certificate.SharedKeys.v28292, maskMove82), (EN.Certificate.SharedKeys.v27570, maskMove7), (EN.Certificate.SharedKeys.v28384, maskMove8), (EN.Certificate.SharedKeys.v31326, maskMove13), (EN.Certificate.SharedKeys.v31362, maskMove84), (EN.Certificate.SharedKeys.v31669, maskMove15), (EN.Certificate.SharedKeys.v31713, maskMove85), (EN.Certificate.SharedKeys.v32623, maskMove21), (EN.Certificate.SharedKeys.v32689, maskMove22), (EN.Certificate.SharedKeys.v32755, maskMove23), (EN.Certificate.SharedKeys.v32833, maskMove24), (EN.Certificate.SharedKeys.v32886, maskMove29), (EN.Certificate.SharedKeys.v32944, maskMove30), (EN.Certificate.SharedKeys.v33002, maskMove31), (EN.Certificate.SharedKeys.v33071, maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex2 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-1305749) 33554432, #[(⟨6, 761, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 3, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6890, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06121, maskMove0), (EN.Certificate.SharedKeys.v18398, maskMove99), (EN.Certificate.SharedKeys.v18653, maskMove69), (EN.Certificate.SharedKeys.v19414, maskMove88), (EN.Certificate.SharedKeys.v19573, maskMove70), (EN.Certificate.SharedKeys.v22687, maskMove95), (EN.Certificate.SharedKeys.v22933, maskMove71), (EN.Certificate.SharedKeys.v23225, maskMove89), (EN.Certificate.SharedKeys.v23300, maskMove72), (EN.Certificate.SharedKeys.v25753, maskMove100), (EN.Certificate.SharedKeys.v25888, maskMove77), (EN.Certificate.SharedKeys.v26557, maskMove92), (EN.Certificate.SharedKeys.v26799, maskMove78), (EN.Certificate.SharedKeys.v30427, maskMove97), (EN.Certificate.SharedKeys.v30467, maskMove79), (EN.Certificate.SharedKeys.v30903, maskMove93), (EN.Certificate.SharedKeys.v30952, maskMove80), (EN.Certificate.SharedKeys.v27431, maskMove9), (EN.Certificate.SharedKeys.v28299, maskMove83), (EN.Certificate.SharedKeys.v27585, maskMove11), (EN.Certificate.SharedKeys.v28401, maskMove12), (EN.Certificate.SharedKeys.v31326, maskMove13), (EN.Certificate.SharedKeys.v31362, maskMove84), (EN.Certificate.SharedKeys.v31669, maskMove15), (EN.Certificate.SharedKeys.v31713, maskMove85), (EN.Certificate.SharedKeys.v32624, maskMove25), (EN.Certificate.SharedKeys.v32690, maskMove26), (EN.Certificate.SharedKeys.v32756, maskMove27), (EN.Certificate.SharedKeys.v32834, maskMove28), (EN.Certificate.SharedKeys.v32886, maskMove29), (EN.Certificate.SharedKeys.v32944, maskMove30), (EN.Certificate.SharedKeys.v33002, maskMove31), (EN.Certificate.SharedKeys.v33071, maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex3 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-242513) 33554432, #[(⟨6, 761, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39523, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06120, maskMove0), (EN.Certificate.SharedKeys.v21769, maskMove101), (EN.Certificate.SharedKeys.v22114, maskMove73), (EN.Certificate.SharedKeys.v24186, maskMove90), (EN.Certificate.SharedKeys.v24303, maskMove74), (EN.Certificate.SharedKeys.v25749, maskMove96), (EN.Certificate.SharedKeys.v25886, maskMove75), (EN.Certificate.SharedKeys.v26554, maskMove91), (EN.Certificate.SharedKeys.v26796, maskMove76), (EN.Certificate.SharedKeys.v25753, maskMove100), (EN.Certificate.SharedKeys.v25888, maskMove77), (EN.Certificate.SharedKeys.v26557, maskMove92), (EN.Certificate.SharedKeys.v26799, maskMove78), (EN.Certificate.SharedKeys.v30427, maskMove97), (EN.Certificate.SharedKeys.v30467, maskMove79), (EN.Certificate.SharedKeys.v30903, maskMove93), (EN.Certificate.SharedKeys.v30952, maskMove80), (EN.Certificate.SharedKeys.v32068, maskMove102), (EN.Certificate.SharedKeys.v32103, maskMove18), (EN.Certificate.SharedKeys.v32537, maskMove19), (EN.Certificate.SharedKeys.v32572, maskMove20), (EN.Certificate.SharedKeys.v32623, maskMove21), (EN.Certificate.SharedKeys.v32689, maskMove22), (EN.Certificate.SharedKeys.v32755, maskMove23), (EN.Certificate.SharedKeys.v32833, maskMove24), (EN.Certificate.SharedKeys.v32624, maskMove25), (EN.Certificate.SharedKeys.v32690, maskMove26), (EN.Certificate.SharedKeys.v32756, maskMove27), (EN.Certificate.SharedKeys.v32834, maskMove28), (EN.Certificate.SharedKeys.v32886, maskMove29), (EN.Certificate.SharedKeys.v32944, maskMove30), (EN.Certificate.SharedKeys.v33002, maskMove31), (EN.Certificate.SharedKeys.v33071, maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex4 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-20153) 1048576, #[(⟨6, 761, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 3, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 41954, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42419, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06119, maskMove0), (EN.Certificate.SharedKeys.v24167, maskMove1), (EN.Certificate.SharedKeys.v25146, maskMove81), (EN.Certificate.SharedKeys.v24575, maskMove3), (EN.Certificate.SharedKeys.v25207, maskMove4), (EN.Certificate.SharedKeys.v27426, maskMove98), (EN.Certificate.SharedKeys.v28292, maskMove82), (EN.Certificate.SharedKeys.v27570, maskMove7), (EN.Certificate.SharedKeys.v28384, maskMove8), (EN.Certificate.SharedKeys.v27431, maskMove9), (EN.Certificate.SharedKeys.v28299, maskMove83), (EN.Certificate.SharedKeys.v27585, maskMove11), (EN.Certificate.SharedKeys.v28401, maskMove12), (EN.Certificate.SharedKeys.v31326, maskMove13), (EN.Certificate.SharedKeys.v31362, maskMove84), (EN.Certificate.SharedKeys.v31669, maskMove15), (EN.Certificate.SharedKeys.v31713, maskMove85), (EN.Certificate.SharedKeys.v32068, maskMove102), (EN.Certificate.SharedKeys.v32103, maskMove18), (EN.Certificate.SharedKeys.v32537, maskMove19), (EN.Certificate.SharedKeys.v32572, maskMove20), (EN.Certificate.SharedKeys.v32623, maskMove21), (EN.Certificate.SharedKeys.v32689, maskMove22), (EN.Certificate.SharedKeys.v32755, maskMove23), (EN.Certificate.SharedKeys.v32833, maskMove24), (EN.Certificate.SharedKeys.v32624, maskMove25), (EN.Certificate.SharedKeys.v32690, maskMove26), (EN.Certificate.SharedKeys.v32756, maskMove27), (EN.Certificate.SharedKeys.v32834, maskMove28), (EN.Certificate.SharedKeys.v32886, maskMove29), (EN.Certificate.SharedKeys.v32944, maskMove30), (EN.Certificate.SharedKeys.v33002, maskMove31), (EN.Certificate.SharedKeys.v33071, maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex5 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (1, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-31367) 67108864, #[(⟨5, 207, 0, 6, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 207, 0, 6, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 761, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1887, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 5949, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5919, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5951, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6654, 1, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 11, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02463, maskMove33), (EN.Certificate.SharedKeys.v06130, maskMove62), (EN.Certificate.SharedKeys.v07371, maskMove54), (EN.Certificate.SharedKeys.v12392, maskMove60), (EN.Certificate.SharedKeys.v12489, maskMove55), (EN.Certificate.SharedKeys.v09703, maskMove63), (EN.Certificate.SharedKeys.v10175, maskMove56), (EN.Certificate.SharedKeys.v12924, maskMove61), (EN.Certificate.SharedKeys.v13283, maskMove57), (EN.Certificate.SharedKeys.v09703, maskMove42), (EN.Certificate.SharedKeys.v10175, maskMove43), (EN.Certificate.SharedKeys.v12924, maskMove44), (EN.Certificate.SharedKeys.v13283, maskMove45), (EN.Certificate.SharedKeys.v12945, maskMove46), (EN.Certificate.SharedKeys.v13304, maskMove47), (EN.Certificate.SharedKeys.v14521, maskMove48), (EN.Certificate.SharedKeys.v14582, maskMove49)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex4 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (1, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-739813) 67108864, #[(⟨5, 207, 0, 6, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 207, 0, 6, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 671, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 927, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1887, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 5919, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5919, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5951, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5951, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 11, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02473, maskMove33), (EN.Certificate.SharedKeys.v04876, maskMove50), (EN.Certificate.SharedKeys.v07316, maskMove51), (EN.Certificate.SharedKeys.v07352, maskMove52), (EN.Certificate.SharedKeys.v10092, maskMove53), (EN.Certificate.SharedKeys.v07352, maskMove35), (EN.Certificate.SharedKeys.v10092, maskMove37), (EN.Certificate.SharedKeys.v12461, maskMove39), (EN.Certificate.SharedKeys.v13171, maskMove41), (EN.Certificate.SharedKeys.v07371, maskMove54), (EN.Certificate.SharedKeys.v12489, maskMove55), (EN.Certificate.SharedKeys.v10175, maskMove56), (EN.Certificate.SharedKeys.v13283, maskMove57), (EN.Certificate.SharedKeys.v10175, maskMove43), (EN.Certificate.SharedKeys.v13283, maskMove45), (EN.Certificate.SharedKeys.v13304, maskMove47), (EN.Certificate.SharedKeys.v14582, maskMove49)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (1, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-254779) 67108864, #[(⟨5, 207, 0, 6, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 207, 0, 6, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 761, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 1, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 11, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02465, maskMove103), (EN.Certificate.SharedKeys.v06185, maskMove64), (EN.Certificate.SharedKeys.v07352, maskMove52), (EN.Certificate.SharedKeys.v09646, maskMove59), (EN.Certificate.SharedKeys.v10092, maskMove53), (EN.Certificate.SharedKeys.v12354, maskMove38), (EN.Certificate.SharedKeys.v12461, maskMove39), (EN.Certificate.SharedKeys.v12856, maskMove40), (EN.Certificate.SharedKeys.v13171, maskMove41), (EN.Certificate.SharedKeys.v09703, maskMove63), (EN.Certificate.SharedKeys.v10175, maskMove56), (EN.Certificate.SharedKeys.v12924, maskMove61), (EN.Certificate.SharedKeys.v13283, maskMove57), (EN.Certificate.SharedKeys.v12945, maskMove46), (EN.Certificate.SharedKeys.v13304, maskMove47), (EN.Certificate.SharedKeys.v14521, maskMove48), (EN.Certificate.SharedKeys.v14582, maskMove49)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-254779) 67108864, #[(⟨5, 207, 0, 6, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 207, 0, 6, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 761, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 3, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 1, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 11, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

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

end EN.Certificate.ReplayDegreeRows.Rows06912
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06928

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
  source := 911
  destination := 761
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 4
  source := 927
  destination := 927
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 4
  source := 2959
  destination := 1883
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 4
  source := 2975
  destination := 1887
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 4
  source := 9103
  destination := 1883
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 4
  source := 9119
  destination := 1887
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 4
  source := 11151
  destination := 5949
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 4
  source := 11167
  destination := 5951
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 4
  source := 17295
  destination := 5911
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 4
  source := 17311
  destination := 5919
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 4
  source := 19343
  destination := 5949
  witness := ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 4
  source := 19359
  destination := 5951
  witness := ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 4
  source := 25487
  destination := 5949
  witness := ⟨#[0, 3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 4
  source := 25503
  destination := 5951
  witness := ⟨#[0, 3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩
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
  source := 761
  destination := 761
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 2553
  destination := 2553
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 3577
  destination := 3065
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 18937
  destination := 6905
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 19961
  destination := 7157
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 133625
  destination := 6905
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 134649
  destination := 7157
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 150009
  destination := 39673
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 151033
  destination := 39923
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 526841
  destination := 39539
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 527865
  destination := 41965
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 543225
  destination := 43885
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 544249
  destination := 44013
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 657913
  destination := 43885
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 658937
  destination := 44013
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 674297
  destination := 48051
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 675321
  destination := 48115
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 1051129
  destination := 42419
  witness := ⟨#[0, 1, 3, 4, 6, 2, 5], #[0, 1, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 1052153
  destination := 42423
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 1067513
  destination := 44467
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 1068537
  destination := 44471
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 1182201
  destination := 44467
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 1183225
  destination := 44471
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 1198585
  destination := 48563
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1199609
  destination := 48627
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1575417
  destination := 48691
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1576441
  destination := 48755
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1591801
  destination := 48757
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1592825
  destination := 48759
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1706489
  destination := 48757
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1707513
  destination := 48759
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1722873
  destination := 48765
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1723897
  destination := 48767
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 3545
  destination := 2863
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 19929
  destination := 7153
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 134617
  destination := 7153
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 151001
  destination := 39921
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 527833
  destination := 41955
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 544217
  destination := 44009
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 658905
  destination := 44009
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 675289
  destination := 48113
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1052121
  destination := 42109
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 1068505
  destination := 44343
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 1183193
  destination := 44343
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 1199577
  destination := 48625
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 1576409
  destination := 48754
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 1592793
  destination := 48758
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 1707481
  destination := 48758
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 1723865
  destination := 48766
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 4
  source := 761
  destination := 761
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 18905
  destination := 6890
  witness := ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 149977
  destination := 39665
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 543193
  destination := 43878
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 674265
  destination := 48049
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 5
  source := 1067481
  destination := 44339
  witness := ⟨#[2, 0, 1, 6, 5, 3, 4], #[1, 2, 0, 5, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 5
  source := 1198553
  destination := 48561
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 5
  source := 1591769
  destination := 48756
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 5
  source := 1722841
  destination := 48764
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 5
  source := 526809
  destination := 39523
  witness := ⟨#[1, 2, 3, 4, 0, 5, 6], #[4, 0, 1, 2, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 5
  source := 657881
  destination := 43878
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 5
  source := 1575385
  destination := 48690
  witness := ⟨#[5, 2, 3, 4, 0, 1, 6], #[4, 5, 1, 2, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 5
  source := 1706457
  destination := 48756
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 5
  source := 1051097
  destination := 41954
  witness := ⟨#[2, 1, 3, 4, 5, 0, 6], #[5, 1, 0, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove80 : CheckedMaskMove where
  level := 5
  source := 1182169
  destination := 44339
  witness := ⟨#[2, 0, 6, 1, 5, 3, 4], #[1, 3, 0, 5, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove81 : CheckedMaskMove where
  level := 4
  source := 17039
  destination := 761
  witness := ⟨#[1, 4, 2, 3, 0, 5], #[4, 0, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 17055
  destination := 927
  witness := ⟨#[0, 4, 2, 3, 1, 5], #[0, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 19087
  destination := 1883
  witness := ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 19103
  destination := 1887
  witness := ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 25231
  destination := 1883
  witness := ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 25247
  destination := 1887
  witness := ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 27279
  destination := 5949
  witness := ⟨#[0, 5, 3, 4, 1, 2], #[0, 4, 5, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 27295
  destination := 5951
  witness := ⟨#[0, 5, 3, 4, 1, 2], #[0, 4, 5, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 671
  destination := 671
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 2719
  destination := 927
  witness := ⟨#[0, 2, 1, 4, 3, 5], #[0, 2, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 8863
  destination := 927
  witness := ⟨#[0, 2, 4, 1, 3, 5], #[0, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 10911
  destination := 5919
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 3
  source := 207
  destination := 207
  witness := ⟨#[0, 1, 3, 2, 4], #[0, 1, 3, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 2703
  destination := 761
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 10895
  destination := 5911
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 3
  source := 207
  destination := 207
  witness := ⟨#[0, 2, 1, 4, 3], #[0, 2, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 5
  source := 1067481
  destination := 44339
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (1, 4), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (226631) 67108864, #[(⟨5, 207, 0, 6, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 207, 0, 6, #[0, 1, 0, 0, 1]⟩, -1), (⟨6, 761, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5911, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 927, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5919, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5949, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1887, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5951, 2, 12, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5949, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 1, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 11, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02469, maskMove0), (EN.Certificate.SharedKeys.v06077, maskMove1), (EN.Certificate.SharedKeys.v07316, maskMove2), (EN.Certificate.SharedKeys.v09646, maskMove3), (EN.Certificate.SharedKeys.v10092, maskMove4), (EN.Certificate.SharedKeys.v09646, maskMove5), (EN.Certificate.SharedKeys.v10092, maskMove6), (EN.Certificate.SharedKeys.v12856, maskMove7), (EN.Certificate.SharedKeys.v13171, maskMove8), (EN.Certificate.SharedKeys.v12392, maskMove9), (EN.Certificate.SharedKeys.v12489, maskMove10), (EN.Certificate.SharedKeys.v12924, maskMove11), (EN.Certificate.SharedKeys.v13283, maskMove12), (EN.Certificate.SharedKeys.v12924, maskMove13), (EN.Certificate.SharedKeys.v13283, maskMove14), (EN.Certificate.SharedKeys.v14521, maskMove15), (EN.Certificate.SharedKeys.v14582, maskMove16)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-1602965) 67108864, #[(⟨6, 761, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 3, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39673, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48051, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42419, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44471, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48563, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48765, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06130, maskMove17), (EN.Certificate.SharedKeys.v16536, maskMove18), (EN.Certificate.SharedKeys.v17306, maskMove19), (EN.Certificate.SharedKeys.v18654, maskMove20), (EN.Certificate.SharedKeys.v19574, maskMove21), (EN.Certificate.SharedKeys.v18654, maskMove22), (EN.Certificate.SharedKeys.v19574, maskMove23), (EN.Certificate.SharedKeys.v22934, maskMove24), (EN.Certificate.SharedKeys.v23301, maskMove25), (EN.Certificate.SharedKeys.v22112, maskMove26), (EN.Certificate.SharedKeys.v24304, maskMove27), (EN.Certificate.SharedKeys.v25887, maskMove28), (EN.Certificate.SharedKeys.v26798, maskMove29), (EN.Certificate.SharedKeys.v25887, maskMove30), (EN.Certificate.SharedKeys.v26798, maskMove31), (EN.Certificate.SharedKeys.v30468, maskMove32), (EN.Certificate.SharedKeys.v30953, maskMove33), (EN.Certificate.SharedKeys.v25150, maskMove34), (EN.Certificate.SharedKeys.v25220, maskMove35), (EN.Certificate.SharedKeys.v28304, maskMove36), (EN.Certificate.SharedKeys.v28408, maskMove37), (EN.Certificate.SharedKeys.v28304, maskMove38), (EN.Certificate.SharedKeys.v28408, maskMove39), (EN.Certificate.SharedKeys.v31363, maskMove40), (EN.Certificate.SharedKeys.v31714, maskMove41), (EN.Certificate.SharedKeys.v32104, maskMove42), (EN.Certificate.SharedKeys.v32573, maskMove43), (EN.Certificate.SharedKeys.v32691, maskMove44), (EN.Certificate.SharedKeys.v32835, maskMove45), (EN.Certificate.SharedKeys.v32691, maskMove46), (EN.Certificate.SharedKeys.v32835, maskMove47), (EN.Certificate.SharedKeys.v32945, maskMove48), (EN.Certificate.SharedKeys.v33072, maskMove49)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-1861839) 67108864, #[(⟨6, 761, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 3, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39921, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48113, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44471, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48625, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48766, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06129, maskMove17), (EN.Certificate.SharedKeys.v16760, maskMove50), (EN.Certificate.SharedKeys.v17306, maskMove19), (EN.Certificate.SharedKeys.v19415, maskMove51), (EN.Certificate.SharedKeys.v19574, maskMove21), (EN.Certificate.SharedKeys.v19415, maskMove52), (EN.Certificate.SharedKeys.v19574, maskMove23), (EN.Certificate.SharedKeys.v23226, maskMove53), (EN.Certificate.SharedKeys.v23301, maskMove25), (EN.Certificate.SharedKeys.v24185, maskMove54), (EN.Certificate.SharedKeys.v24304, maskMove27), (EN.Certificate.SharedKeys.v26556, maskMove55), (EN.Certificate.SharedKeys.v26798, maskMove29), (EN.Certificate.SharedKeys.v26556, maskMove56), (EN.Certificate.SharedKeys.v26798, maskMove31), (EN.Certificate.SharedKeys.v30904, maskMove57), (EN.Certificate.SharedKeys.v30953, maskMove33), (EN.Certificate.SharedKeys.v24586, maskMove58), (EN.Certificate.SharedKeys.v25220, maskMove35), (EN.Certificate.SharedKeys.v27591, maskMove59), (EN.Certificate.SharedKeys.v28408, maskMove37), (EN.Certificate.SharedKeys.v27591, maskMove60), (EN.Certificate.SharedKeys.v28408, maskMove39), (EN.Certificate.SharedKeys.v31670, maskMove61), (EN.Certificate.SharedKeys.v31714, maskMove41), (EN.Certificate.SharedKeys.v32538, maskMove62), (EN.Certificate.SharedKeys.v32573, maskMove43), (EN.Certificate.SharedKeys.v32757, maskMove63), (EN.Certificate.SharedKeys.v32835, maskMove45), (EN.Certificate.SharedKeys.v32757, maskMove64), (EN.Certificate.SharedKeys.v32835, maskMove47), (EN.Certificate.SharedKeys.v33003, maskMove65), (EN.Certificate.SharedKeys.v33072, maskMove49)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex1 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-83605) 8388608, #[(⟨6, 761, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6890, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06128, maskMove66), (EN.Certificate.SharedKeys.v18399, maskMove67), (EN.Certificate.SharedKeys.v18654, maskMove20), (EN.Certificate.SharedKeys.v19415, maskMove51), (EN.Certificate.SharedKeys.v19574, maskMove21), (EN.Certificate.SharedKeys.v22688, maskMove68), (EN.Certificate.SharedKeys.v22934, maskMove24), (EN.Certificate.SharedKeys.v23226, maskMove53), (EN.Certificate.SharedKeys.v23301, maskMove25), (EN.Certificate.SharedKeys.v25752, maskMove69), (EN.Certificate.SharedKeys.v25887, maskMove28), (EN.Certificate.SharedKeys.v26556, maskMove55), (EN.Certificate.SharedKeys.v26798, maskMove29), (EN.Certificate.SharedKeys.v30428, maskMove70), (EN.Certificate.SharedKeys.v30468, maskMove32), (EN.Certificate.SharedKeys.v30904, maskMove57), (EN.Certificate.SharedKeys.v30953, maskMove33), (EN.Certificate.SharedKeys.v27433, maskMove71), (EN.Certificate.SharedKeys.v28304, maskMove36), (EN.Certificate.SharedKeys.v27591, maskMove59), (EN.Certificate.SharedKeys.v28408, maskMove37), (EN.Certificate.SharedKeys.v31327, maskMove72), (EN.Certificate.SharedKeys.v31363, maskMove40), (EN.Certificate.SharedKeys.v31670, maskMove61), (EN.Certificate.SharedKeys.v31714, maskMove41), (EN.Certificate.SharedKeys.v32625, maskMove73), (EN.Certificate.SharedKeys.v32691, maskMove44), (EN.Certificate.SharedKeys.v32757, maskMove63), (EN.Certificate.SharedKeys.v32835, maskMove45), (EN.Certificate.SharedKeys.v32887, maskMove74), (EN.Certificate.SharedKeys.v32945, maskMove48), (EN.Certificate.SharedKeys.v33003, maskMove65), (EN.Certificate.SharedKeys.v33072, maskMove49)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex2 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def row4 : WeightedRow := ⟨mkRat (-83605) 8388608, #[(⟨6, 761, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 3, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6890, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (13091) 67108864, #[(⟨6, 761, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39523, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43885, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44009, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48049, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48764, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06127, maskMove17), (EN.Certificate.SharedKeys.v21767, maskMove75), (EN.Certificate.SharedKeys.v22112, maskMove26), (EN.Certificate.SharedKeys.v24185, maskMove54), (EN.Certificate.SharedKeys.v24304, maskMove27), (EN.Certificate.SharedKeys.v25752, maskMove69), (EN.Certificate.SharedKeys.v25887, maskMove28), (EN.Certificate.SharedKeys.v26556, maskMove55), (EN.Certificate.SharedKeys.v26798, maskMove29), (EN.Certificate.SharedKeys.v25752, maskMove76), (EN.Certificate.SharedKeys.v25887, maskMove30), (EN.Certificate.SharedKeys.v26556, maskMove56), (EN.Certificate.SharedKeys.v26798, maskMove31), (EN.Certificate.SharedKeys.v30428, maskMove70), (EN.Certificate.SharedKeys.v30468, maskMove32), (EN.Certificate.SharedKeys.v30904, maskMove57), (EN.Certificate.SharedKeys.v30953, maskMove33), (EN.Certificate.SharedKeys.v32058, maskMove77), (EN.Certificate.SharedKeys.v32104, maskMove42), (EN.Certificate.SharedKeys.v32538, maskMove62), (EN.Certificate.SharedKeys.v32573, maskMove43), (EN.Certificate.SharedKeys.v32625, maskMove73), (EN.Certificate.SharedKeys.v32691, maskMove44), (EN.Certificate.SharedKeys.v32757, maskMove63), (EN.Certificate.SharedKeys.v32835, maskMove45), (EN.Certificate.SharedKeys.v32625, maskMove78), (EN.Certificate.SharedKeys.v32691, maskMove46), (EN.Certificate.SharedKeys.v32757, maskMove64), (EN.Certificate.SharedKeys.v32835, maskMove47), (EN.Certificate.SharedKeys.v32887, maskMove74), (EN.Certificate.SharedKeys.v32945, maskMove48), (EN.Certificate.SharedKeys.v33003, maskMove65), (EN.Certificate.SharedKeys.v33072, maskMove49)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex4 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-1174049) 67108864, #[(⟨6, 761, 3, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 41954, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42419, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44467, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44343, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44471, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48561, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48764, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06126, maskMove17), (EN.Certificate.SharedKeys.v24170, maskMove79), (EN.Certificate.SharedKeys.v25150, maskMove34), (EN.Certificate.SharedKeys.v24586, maskMove58), (EN.Certificate.SharedKeys.v25220, maskMove35), (EN.Certificate.SharedKeys.v27433, maskMove71), (EN.Certificate.SharedKeys.v28304, maskMove36), (EN.Certificate.SharedKeys.v27591, maskMove59), (EN.Certificate.SharedKeys.v28408, maskMove37), (EN.Certificate.SharedKeys.v27433, maskMove80), (EN.Certificate.SharedKeys.v28304, maskMove38), (EN.Certificate.SharedKeys.v27591, maskMove60), (EN.Certificate.SharedKeys.v28408, maskMove39), (EN.Certificate.SharedKeys.v31327, maskMove72), (EN.Certificate.SharedKeys.v31363, maskMove40), (EN.Certificate.SharedKeys.v31670, maskMove61), (EN.Certificate.SharedKeys.v31714, maskMove41), (EN.Certificate.SharedKeys.v32058, maskMove77), (EN.Certificate.SharedKeys.v32104, maskMove42), (EN.Certificate.SharedKeys.v32538, maskMove62), (EN.Certificate.SharedKeys.v32573, maskMove43), (EN.Certificate.SharedKeys.v32625, maskMove73), (EN.Certificate.SharedKeys.v32691, maskMove44), (EN.Certificate.SharedKeys.v32757, maskMove63), (EN.Certificate.SharedKeys.v32835, maskMove45), (EN.Certificate.SharedKeys.v32625, maskMove78), (EN.Certificate.SharedKeys.v32691, maskMove46), (EN.Certificate.SharedKeys.v32757, maskMove64), (EN.Certificate.SharedKeys.v32835, maskMove47), (EN.Certificate.SharedKeys.v32887, maskMove74), (EN.Certificate.SharedKeys.v32945, maskMove48), (EN.Certificate.SharedKeys.v33003, maskMove65), (EN.Certificate.SharedKeys.v33072, maskMove49)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex5 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 3 ⟨207, (1, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (-648881) 33554432, #[(⟨5, 207, 6, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 207, 6, 7, #[0, 0, 0, 0, 2]⟩, -1), (⟨6, 761, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 7, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 1887, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 5949, 8, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 8, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5919, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5949, 8, 12, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5951, 8, 12, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 6654, 11, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 11, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02507, maskMove0), (EN.Certificate.SharedKeys.v06136, maskMove81), (EN.Certificate.SharedKeys.v07400, maskMove82), (EN.Certificate.SharedKeys.v12415, maskMove9), (EN.Certificate.SharedKeys.v12504, maskMove10), (EN.Certificate.SharedKeys.v09742, maskMove83), (EN.Certificate.SharedKeys.v10214, maskMove84), (EN.Certificate.SharedKeys.v13000, maskMove11), (EN.Certificate.SharedKeys.v13359, maskMove12), (EN.Certificate.SharedKeys.v09742, maskMove85), (EN.Certificate.SharedKeys.v10214, maskMove86), (EN.Certificate.SharedKeys.v13000, maskMove13), (EN.Certificate.SharedKeys.v13359, maskMove14), (EN.Certificate.SharedKeys.v13002, maskMove87), (EN.Certificate.SharedKeys.v13361, maskMove88), (EN.Certificate.SharedKeys.v14537, maskMove15), (EN.Certificate.SharedKeys.v14598, maskMove16)]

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
  replayPatternAt 3 ⟨207, (1, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-779323) 67108864, #[(⟨5, 207, 6, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 207, 6, 7, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 671, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 927, 7, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 1887, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 5919, 8, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 8, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5919, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5951, 8, 12, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5951, 8, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 11, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02511, maskMove0), (EN.Certificate.SharedKeys.v04902, maskMove89), (EN.Certificate.SharedKeys.v07398, maskMove2), (EN.Certificate.SharedKeys.v07399, maskMove90), (EN.Certificate.SharedKeys.v10212, maskMove4), (EN.Certificate.SharedKeys.v07399, maskMove91), (EN.Certificate.SharedKeys.v10212, maskMove6), (EN.Certificate.SharedKeys.v12502, maskMove92), (EN.Certificate.SharedKeys.v13358, maskMove8), (EN.Certificate.SharedKeys.v07400, maskMove82), (EN.Certificate.SharedKeys.v12504, maskMove10), (EN.Certificate.SharedKeys.v10214, maskMove84), (EN.Certificate.SharedKeys.v13359, maskMove12), (EN.Certificate.SharedKeys.v10214, maskMove86), (EN.Certificate.SharedKeys.v13359, maskMove14), (EN.Certificate.SharedKeys.v13361, maskMove88), (EN.Certificate.SharedKeys.v14598, maskMove16)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 3 ⟨207, (1, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-370321) 67108864, #[(⟨5, 207, 6, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 207, 6, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 761, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 927, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 8, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 8, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 8, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 8, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 8, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 8, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 8, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 11, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 8, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 11, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02508, maskMove93), (EN.Certificate.SharedKeys.v06134, maskMove94), (EN.Certificate.SharedKeys.v07399, maskMove90), (EN.Certificate.SharedKeys.v09740, maskMove3), (EN.Certificate.SharedKeys.v10212, maskMove4), (EN.Certificate.SharedKeys.v12413, maskMove95), (EN.Certificate.SharedKeys.v12502, maskMove92), (EN.Certificate.SharedKeys.v12999, maskMove7), (EN.Certificate.SharedKeys.v13358, maskMove8), (EN.Certificate.SharedKeys.v09742, maskMove83), (EN.Certificate.SharedKeys.v10214, maskMove84), (EN.Certificate.SharedKeys.v13000, maskMove11), (EN.Certificate.SharedKeys.v13359, maskMove12), (EN.Certificate.SharedKeys.v13002, maskMove87), (EN.Certificate.SharedKeys.v13361, maskMove88), (EN.Certificate.SharedKeys.v14537, maskMove15), (EN.Certificate.SharedKeys.v14598, maskMove16)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-370321) 67108864, #[(⟨5, 207, 6, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 207, 6, 7, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 761, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 927, 7, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 8, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 8, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 8, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 8, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 8, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 8, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 8, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 11, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 8, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 11, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  replayPatternAt 3 ⟨207, (1, 4), (2, 3), #[0, 0, 0, 0, 1]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-127197) 16777216, #[(⟨5, 207, 6, 7, #[0, 0, 0, 0, 1]⟩, 1), (⟨5, 207, 6, 7, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 761, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5911, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 927, 7, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5919, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5949, 8, 12, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 1887, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, -2), (⟨6, 5951, 8, 12, #[0, 0, 0, 0, 1, 0]⟩, -2), (⟨6, 5949, 8, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 11, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 8, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 11, 12, #[0, 0, 0, 0, 0, 1]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02509, maskMove96), (EN.Certificate.SharedKeys.v06133, maskMove1), (EN.Certificate.SharedKeys.v07398, maskMove2), (EN.Certificate.SharedKeys.v09740, maskMove3), (EN.Certificate.SharedKeys.v10212, maskMove4), (EN.Certificate.SharedKeys.v09740, maskMove5), (EN.Certificate.SharedKeys.v10212, maskMove6), (EN.Certificate.SharedKeys.v12999, maskMove7), (EN.Certificate.SharedKeys.v13358, maskMove8), (EN.Certificate.SharedKeys.v12415, maskMove9), (EN.Certificate.SharedKeys.v12504, maskMove10), (EN.Certificate.SharedKeys.v13000, maskMove11), (EN.Certificate.SharedKeys.v13359, maskMove12), (EN.Certificate.SharedKeys.v13000, maskMove13), (EN.Certificate.SharedKeys.v13359, maskMove14), (EN.Certificate.SharedKeys.v14537, maskMove15), (EN.Certificate.SharedKeys.v14598, maskMove16)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-1612003) 33554432, #[(⟨6, 761, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39673, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48051, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42419, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44471, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48563, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48765, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06136, maskMove17), (EN.Certificate.SharedKeys.v16537, maskMove18), (EN.Certificate.SharedKeys.v17308, maskMove19), (EN.Certificate.SharedKeys.v18655, maskMove20), (EN.Certificate.SharedKeys.v19576, maskMove21), (EN.Certificate.SharedKeys.v18655, maskMove22), (EN.Certificate.SharedKeys.v19576, maskMove23), (EN.Certificate.SharedKeys.v22935, maskMove24), (EN.Certificate.SharedKeys.v23303, maskMove25), (EN.Certificate.SharedKeys.v22115, maskMove26), (EN.Certificate.SharedKeys.v24306, maskMove27), (EN.Certificate.SharedKeys.v25890, maskMove28), (EN.Certificate.SharedKeys.v26801, maskMove29), (EN.Certificate.SharedKeys.v25890, maskMove30), (EN.Certificate.SharedKeys.v26801, maskMove31), (EN.Certificate.SharedKeys.v30469, maskMove32), (EN.Certificate.SharedKeys.v30954, maskMove33), (EN.Certificate.SharedKeys.v25152, maskMove34), (EN.Certificate.SharedKeys.v25233, maskMove35), (EN.Certificate.SharedKeys.v28307, maskMove36), (EN.Certificate.SharedKeys.v28425, maskMove37), (EN.Certificate.SharedKeys.v28307, maskMove38), (EN.Certificate.SharedKeys.v28425, maskMove39), (EN.Certificate.SharedKeys.v31364, maskMove40), (EN.Certificate.SharedKeys.v31715, maskMove41), (EN.Certificate.SharedKeys.v32105, maskMove42), (EN.Certificate.SharedKeys.v32574, maskMove43), (EN.Certificate.SharedKeys.v32692, maskMove44), (EN.Certificate.SharedKeys.v32836, maskMove45), (EN.Certificate.SharedKeys.v32692, maskMove46), (EN.Certificate.SharedKeys.v32836, maskMove47), (EN.Certificate.SharedKeys.v32946, maskMove48), (EN.Certificate.SharedKeys.v33073, maskMove49)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-259515) 16777216, #[(⟨6, 761, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39921, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48113, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44471, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48625, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48766, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06135, maskMove17), (EN.Certificate.SharedKeys.v16769, maskMove50), (EN.Certificate.SharedKeys.v17308, maskMove19), (EN.Certificate.SharedKeys.v19416, maskMove51), (EN.Certificate.SharedKeys.v19576, maskMove21), (EN.Certificate.SharedKeys.v19416, maskMove52), (EN.Certificate.SharedKeys.v19576, maskMove23), (EN.Certificate.SharedKeys.v23227, maskMove53), (EN.Certificate.SharedKeys.v23303, maskMove25), (EN.Certificate.SharedKeys.v24189, maskMove54), (EN.Certificate.SharedKeys.v24306, maskMove27), (EN.Certificate.SharedKeys.v26559, maskMove55), (EN.Certificate.SharedKeys.v26801, maskMove29), (EN.Certificate.SharedKeys.v26559, maskMove56), (EN.Certificate.SharedKeys.v26801, maskMove31), (EN.Certificate.SharedKeys.v30907, maskMove57), (EN.Certificate.SharedKeys.v30954, maskMove33), (EN.Certificate.SharedKeys.v24595, maskMove58), (EN.Certificate.SharedKeys.v25233, maskMove35), (EN.Certificate.SharedKeys.v27602, maskMove59), (EN.Certificate.SharedKeys.v28425, maskMove37), (EN.Certificate.SharedKeys.v27602, maskMove60), (EN.Certificate.SharedKeys.v28425, maskMove39), (EN.Certificate.SharedKeys.v31673, maskMove61), (EN.Certificate.SharedKeys.v31715, maskMove41), (EN.Certificate.SharedKeys.v32539, maskMove62), (EN.Certificate.SharedKeys.v32574, maskMove43), (EN.Certificate.SharedKeys.v32758, maskMove63), (EN.Certificate.SharedKeys.v32836, maskMove45), (EN.Certificate.SharedKeys.v32758, maskMove64), (EN.Certificate.SharedKeys.v32836, maskMove47), (EN.Certificate.SharedKeys.v33004, maskMove65), (EN.Certificate.SharedKeys.v33073, maskMove49)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-1078315) 33554432, #[(⟨6, 761, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6890, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06134, maskMove66), (EN.Certificate.SharedKeys.v18396, maskMove67), (EN.Certificate.SharedKeys.v18655, maskMove20), (EN.Certificate.SharedKeys.v19416, maskMove51), (EN.Certificate.SharedKeys.v19576, maskMove21), (EN.Certificate.SharedKeys.v22689, maskMove68), (EN.Certificate.SharedKeys.v22935, maskMove24), (EN.Certificate.SharedKeys.v23227, maskMove53), (EN.Certificate.SharedKeys.v23303, maskMove25), (EN.Certificate.SharedKeys.v25751, maskMove69), (EN.Certificate.SharedKeys.v25890, maskMove28), (EN.Certificate.SharedKeys.v26559, maskMove55), (EN.Certificate.SharedKeys.v26801, maskMove29), (EN.Certificate.SharedKeys.v30431, maskMove70), (EN.Certificate.SharedKeys.v30469, maskMove32), (EN.Certificate.SharedKeys.v30907, maskMove57), (EN.Certificate.SharedKeys.v30954, maskMove33), (EN.Certificate.SharedKeys.v27441, maskMove97), (EN.Certificate.SharedKeys.v28307, maskMove36), (EN.Certificate.SharedKeys.v27602, maskMove59), (EN.Certificate.SharedKeys.v28425, maskMove37), (EN.Certificate.SharedKeys.v31330, maskMove72), (EN.Certificate.SharedKeys.v31364, maskMove40), (EN.Certificate.SharedKeys.v31673, maskMove61), (EN.Certificate.SharedKeys.v31715, maskMove41), (EN.Certificate.SharedKeys.v32626, maskMove73), (EN.Certificate.SharedKeys.v32692, maskMove44), (EN.Certificate.SharedKeys.v32758, maskMove63), (EN.Certificate.SharedKeys.v32836, maskMove45), (EN.Certificate.SharedKeys.v32888, maskMove74), (EN.Certificate.SharedKeys.v32946, maskMove48), (EN.Certificate.SharedKeys.v33004, maskMove65), (EN.Certificate.SharedKeys.v33073, maskMove49)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-1078315) 33554432, #[(⟨6, 761, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6890, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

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

end EN.Certificate.ReplayDegreeRows.Rows06928
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06944

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 4
  source := 761
  destination := 761
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 5
  source := 526809
  destination := 39523
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 526841
  destination := 39539
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 527833
  destination := 41955
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 527865
  destination := 41965
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 543193
  destination := 43878
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 543225
  destination := 43885
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 544217
  destination := 44009
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 544249
  destination := 44013
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 657881
  destination := 43878
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 657913
  destination := 43885
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 658905
  destination := 44009
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 658937
  destination := 44013
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 674265
  destination := 48049
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 674297
  destination := 48051
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 675289
  destination := 48113
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 675321
  destination := 48115
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1575385
  destination := 48690
  witness := ⟨#[5, 2, 3, 4, 0, 1, 6], #[4, 5, 1, 2, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1575417
  destination := 48691
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1576409
  destination := 48754
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1576441
  destination := 48755
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1591769
  destination := 48756
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1591801
  destination := 48757
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1592793
  destination := 48758
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1592825
  destination := 48759
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1706457
  destination := 48756
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1706489
  destination := 48757
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1707481
  destination := 48758
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1707513
  destination := 48759
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1722841
  destination := 48764
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1722873
  destination := 48765
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1723865
  destination := 48766
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1723897
  destination := 48767
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 5
  source := 1051097
  destination := 41954
  witness := ⟨#[2, 1, 3, 4, 5, 0, 6], #[5, 1, 0, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 1051129
  destination := 42419
  witness := ⟨#[0, 1, 3, 4, 6, 2, 5], #[0, 1, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 1052121
  destination := 42109
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 1052153
  destination := 42423
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 1067481
  destination := 44339
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 1067513
  destination := 44467
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 1068505
  destination := 44343
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 1068537
  destination := 44471
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 1182169
  destination := 44339
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1182201
  destination := 44467
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1183193
  destination := 44343
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1183225
  destination := 44471
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1198553
  destination := 48561
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1198585
  destination := 48563
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1199577
  destination := 48625
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1199609
  destination := 48627
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 2553
  destination := 2553
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 3577
  destination := 3065
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 18937
  destination := 6905
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 19961
  destination := 7157
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 133625
  destination := 6905
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 134649
  destination := 7157
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 150009
  destination := 39673
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 151033
  destination := 39923
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1198585
  destination := 48563
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 1199609
  destination := 48627
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 3545
  destination := 2863
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 19929
  destination := 7153
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 134617
  destination := 7153
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 151001
  destination := 39921
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 4
  source := 761
  destination := 761
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 18905
  destination := 6890
  witness := ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 149977
  destination := 39665
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 1575385
  destination := 48690
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 1067513
  destination := 44467
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 18905
  destination := 6890
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 5
  source := 1067481
  destination := 44339
  witness := ⟨#[2, 0, 1, 6, 5, 3, 4], #[1, 2, 0, 5, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 5
  source := 133593
  destination := 6890
  witness := ⟨#[0, 2, 3, 1, 4, 6, 5], #[0, 3, 1, 2, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (-62439) 4194304, #[(⟨6, 761, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39523, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43885, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44009, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48049, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48764, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06133, maskMove0), (EN.Certificate.SharedKeys.v21770, maskMove1), (EN.Certificate.SharedKeys.v22115, maskMove2), (EN.Certificate.SharedKeys.v24189, maskMove3), (EN.Certificate.SharedKeys.v24306, maskMove4), (EN.Certificate.SharedKeys.v25751, maskMove5), (EN.Certificate.SharedKeys.v25890, maskMove6), (EN.Certificate.SharedKeys.v26559, maskMove7), (EN.Certificate.SharedKeys.v26801, maskMove8), (EN.Certificate.SharedKeys.v25751, maskMove9), (EN.Certificate.SharedKeys.v25890, maskMove10), (EN.Certificate.SharedKeys.v26559, maskMove11), (EN.Certificate.SharedKeys.v26801, maskMove12), (EN.Certificate.SharedKeys.v30431, maskMove13), (EN.Certificate.SharedKeys.v30469, maskMove14), (EN.Certificate.SharedKeys.v30907, maskMove15), (EN.Certificate.SharedKeys.v30954, maskMove16), (EN.Certificate.SharedKeys.v32069, maskMove17), (EN.Certificate.SharedKeys.v32105, maskMove18), (EN.Certificate.SharedKeys.v32539, maskMove19), (EN.Certificate.SharedKeys.v32574, maskMove20), (EN.Certificate.SharedKeys.v32626, maskMove21), (EN.Certificate.SharedKeys.v32692, maskMove22), (EN.Certificate.SharedKeys.v32758, maskMove23), (EN.Certificate.SharedKeys.v32836, maskMove24), (EN.Certificate.SharedKeys.v32626, maskMove25), (EN.Certificate.SharedKeys.v32692, maskMove26), (EN.Certificate.SharedKeys.v32758, maskMove27), (EN.Certificate.SharedKeys.v32836, maskMove28), (EN.Certificate.SharedKeys.v32888, maskMove29), (EN.Certificate.SharedKeys.v32946, maskMove30), (EN.Certificate.SharedKeys.v33004, maskMove31), (EN.Certificate.SharedKeys.v33073, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex4 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row1 : WeightedRow := ⟨mkRat (-1246021) 67108864, #[(⟨6, 761, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 41954, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42419, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44467, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44343, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44471, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48561, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48764, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06132, maskMove0), (EN.Certificate.SharedKeys.v24173, maskMove33), (EN.Certificate.SharedKeys.v25152, maskMove34), (EN.Certificate.SharedKeys.v24595, maskMove35), (EN.Certificate.SharedKeys.v25233, maskMove36), (EN.Certificate.SharedKeys.v27441, maskMove37), (EN.Certificate.SharedKeys.v28307, maskMove38), (EN.Certificate.SharedKeys.v27602, maskMove39), (EN.Certificate.SharedKeys.v28425, maskMove40), (EN.Certificate.SharedKeys.v27441, maskMove41), (EN.Certificate.SharedKeys.v28307, maskMove42), (EN.Certificate.SharedKeys.v27602, maskMove43), (EN.Certificate.SharedKeys.v28425, maskMove44), (EN.Certificate.SharedKeys.v31330, maskMove45), (EN.Certificate.SharedKeys.v31364, maskMove46), (EN.Certificate.SharedKeys.v31673, maskMove47), (EN.Certificate.SharedKeys.v31715, maskMove48), (EN.Certificate.SharedKeys.v32069, maskMove17), (EN.Certificate.SharedKeys.v32105, maskMove18), (EN.Certificate.SharedKeys.v32539, maskMove19), (EN.Certificate.SharedKeys.v32574, maskMove20), (EN.Certificate.SharedKeys.v32626, maskMove21), (EN.Certificate.SharedKeys.v32692, maskMove22), (EN.Certificate.SharedKeys.v32758, maskMove23), (EN.Certificate.SharedKeys.v32836, maskMove24), (EN.Certificate.SharedKeys.v32626, maskMove25), (EN.Certificate.SharedKeys.v32692, maskMove26), (EN.Certificate.SharedKeys.v32758, maskMove27), (EN.Certificate.SharedKeys.v32836, maskMove28), (EN.Certificate.SharedKeys.v32888, maskMove29), (EN.Certificate.SharedKeys.v32946, maskMove30), (EN.Certificate.SharedKeys.v33004, maskMove31), (EN.Certificate.SharedKeys.v33073, maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex5 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (-831435) 67108864, #[(⟨6, 761, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39673, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48051, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42419, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44471, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48563, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48765, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06142, maskMove0), (EN.Certificate.SharedKeys.v16538, maskMove49), (EN.Certificate.SharedKeys.v17309, maskMove50), (EN.Certificate.SharedKeys.v18657, maskMove51), (EN.Certificate.SharedKeys.v19577, maskMove52), (EN.Certificate.SharedKeys.v18657, maskMove53), (EN.Certificate.SharedKeys.v19577, maskMove54), (EN.Certificate.SharedKeys.v22937, maskMove55), (EN.Certificate.SharedKeys.v23304, maskMove56), (EN.Certificate.SharedKeys.v22129, maskMove2), (EN.Certificate.SharedKeys.v24308, maskMove4), (EN.Certificate.SharedKeys.v25892, maskMove6), (EN.Certificate.SharedKeys.v26803, maskMove8), (EN.Certificate.SharedKeys.v25892, maskMove10), (EN.Certificate.SharedKeys.v26803, maskMove12), (EN.Certificate.SharedKeys.v30470, maskMove14), (EN.Certificate.SharedKeys.v30955, maskMove16), (EN.Certificate.SharedKeys.v25142, maskMove34), (EN.Certificate.SharedKeys.v25228, maskMove36), (EN.Certificate.SharedKeys.v28296, maskMove38), (EN.Certificate.SharedKeys.v28418, maskMove40), (EN.Certificate.SharedKeys.v28296, maskMove42), (EN.Certificate.SharedKeys.v28418, maskMove44), (EN.Certificate.SharedKeys.v31358, maskMove57), (EN.Certificate.SharedKeys.v31708, maskMove58), (EN.Certificate.SharedKeys.v32106, maskMove18), (EN.Certificate.SharedKeys.v32575, maskMove20), (EN.Certificate.SharedKeys.v32693, maskMove22), (EN.Certificate.SharedKeys.v32837, maskMove24), (EN.Certificate.SharedKeys.v32693, maskMove26), (EN.Certificate.SharedKeys.v32837, maskMove28), (EN.Certificate.SharedKeys.v32947, maskMove30), (EN.Certificate.SharedKeys.v33074, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-836015) 33554432, #[(⟨6, 761, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39921, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48113, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44471, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48625, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48766, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06141, maskMove0), (EN.Certificate.SharedKeys.v16770, maskMove59), (EN.Certificate.SharedKeys.v17309, maskMove50), (EN.Certificate.SharedKeys.v19417, maskMove60), (EN.Certificate.SharedKeys.v19577, maskMove52), (EN.Certificate.SharedKeys.v19417, maskMove61), (EN.Certificate.SharedKeys.v19577, maskMove54), (EN.Certificate.SharedKeys.v23228, maskMove62), (EN.Certificate.SharedKeys.v23304, maskMove56), (EN.Certificate.SharedKeys.v24190, maskMove3), (EN.Certificate.SharedKeys.v24308, maskMove4), (EN.Certificate.SharedKeys.v26561, maskMove7), (EN.Certificate.SharedKeys.v26803, maskMove8), (EN.Certificate.SharedKeys.v26561, maskMove11), (EN.Certificate.SharedKeys.v26803, maskMove12), (EN.Certificate.SharedKeys.v30908, maskMove15), (EN.Certificate.SharedKeys.v30955, maskMove16), (EN.Certificate.SharedKeys.v24589, maskMove35), (EN.Certificate.SharedKeys.v25228, maskMove36), (EN.Certificate.SharedKeys.v27595, maskMove39), (EN.Certificate.SharedKeys.v28418, maskMove40), (EN.Certificate.SharedKeys.v27595, maskMove43), (EN.Certificate.SharedKeys.v28418, maskMove44), (EN.Certificate.SharedKeys.v31659, maskMove47), (EN.Certificate.SharedKeys.v31708, maskMove58), (EN.Certificate.SharedKeys.v32540, maskMove19), (EN.Certificate.SharedKeys.v32575, maskMove20), (EN.Certificate.SharedKeys.v32759, maskMove23), (EN.Certificate.SharedKeys.v32837, maskMove24), (EN.Certificate.SharedKeys.v32759, maskMove27), (EN.Certificate.SharedKeys.v32837, maskMove28), (EN.Certificate.SharedKeys.v33005, maskMove31), (EN.Certificate.SharedKeys.v33074, maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (1564455) 67108864, #[(⟨6, 761, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6890, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06140, maskMove63), (EN.Certificate.SharedKeys.v18400, maskMove64), (EN.Certificate.SharedKeys.v18657, maskMove51), (EN.Certificate.SharedKeys.v19417, maskMove60), (EN.Certificate.SharedKeys.v19577, maskMove52), (EN.Certificate.SharedKeys.v22691, maskMove65), (EN.Certificate.SharedKeys.v22937, maskMove55), (EN.Certificate.SharedKeys.v23228, maskMove62), (EN.Certificate.SharedKeys.v23304, maskMove56), (EN.Certificate.SharedKeys.v25755, maskMove5), (EN.Certificate.SharedKeys.v25892, maskMove6), (EN.Certificate.SharedKeys.v26561, maskMove7), (EN.Certificate.SharedKeys.v26803, maskMove8), (EN.Certificate.SharedKeys.v30432, maskMove13), (EN.Certificate.SharedKeys.v30470, maskMove14), (EN.Certificate.SharedKeys.v30908, maskMove15), (EN.Certificate.SharedKeys.v30955, maskMove16), (EN.Certificate.SharedKeys.v27435, maskMove37), (EN.Certificate.SharedKeys.v28296, maskMove38), (EN.Certificate.SharedKeys.v27595, maskMove39), (EN.Certificate.SharedKeys.v28418, maskMove40), (EN.Certificate.SharedKeys.v31318, maskMove45), (EN.Certificate.SharedKeys.v31358, maskMove57), (EN.Certificate.SharedKeys.v31659, maskMove47), (EN.Certificate.SharedKeys.v31708, maskMove58), (EN.Certificate.SharedKeys.v32627, maskMove21), (EN.Certificate.SharedKeys.v32693, maskMove22), (EN.Certificate.SharedKeys.v32759, maskMove23), (EN.Certificate.SharedKeys.v32837, maskMove24), (EN.Certificate.SharedKeys.v32889, maskMove29), (EN.Certificate.SharedKeys.v32947, maskMove30), (EN.Certificate.SharedKeys.v33005, maskMove31), (EN.Certificate.SharedKeys.v33074, maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (1564455) 67108864, #[(⟨6, 761, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6890, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-4764507) 67108864, #[(⟨6, 761, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39523, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43885, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44009, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48049, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48764, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06139, maskMove0), (EN.Certificate.SharedKeys.v21777, maskMove1), (EN.Certificate.SharedKeys.v22129, maskMove2), (EN.Certificate.SharedKeys.v24190, maskMove3), (EN.Certificate.SharedKeys.v24308, maskMove4), (EN.Certificate.SharedKeys.v25755, maskMove5), (EN.Certificate.SharedKeys.v25892, maskMove6), (EN.Certificate.SharedKeys.v26561, maskMove7), (EN.Certificate.SharedKeys.v26803, maskMove8), (EN.Certificate.SharedKeys.v25755, maskMove9), (EN.Certificate.SharedKeys.v25892, maskMove10), (EN.Certificate.SharedKeys.v26561, maskMove11), (EN.Certificate.SharedKeys.v26803, maskMove12), (EN.Certificate.SharedKeys.v30432, maskMove13), (EN.Certificate.SharedKeys.v30470, maskMove14), (EN.Certificate.SharedKeys.v30908, maskMove15), (EN.Certificate.SharedKeys.v30955, maskMove16), (EN.Certificate.SharedKeys.v32070, maskMove66), (EN.Certificate.SharedKeys.v32106, maskMove18), (EN.Certificate.SharedKeys.v32540, maskMove19), (EN.Certificate.SharedKeys.v32575, maskMove20), (EN.Certificate.SharedKeys.v32627, maskMove21), (EN.Certificate.SharedKeys.v32693, maskMove22), (EN.Certificate.SharedKeys.v32759, maskMove23), (EN.Certificate.SharedKeys.v32837, maskMove24), (EN.Certificate.SharedKeys.v32627, maskMove25), (EN.Certificate.SharedKeys.v32693, maskMove26), (EN.Certificate.SharedKeys.v32759, maskMove27), (EN.Certificate.SharedKeys.v32837, maskMove28), (EN.Certificate.SharedKeys.v32889, maskMove29), (EN.Certificate.SharedKeys.v32947, maskMove30), (EN.Certificate.SharedKeys.v33005, maskMove31), (EN.Certificate.SharedKeys.v33074, maskMove32)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex4 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row7 : WeightedRow := ⟨mkRat (100363) 4194304, #[(⟨6, 761, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 41954, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42419, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44467, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44343, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44471, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48561, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48764, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06138, maskMove0), (EN.Certificate.SharedKeys.v24146, maskMove33), (EN.Certificate.SharedKeys.v25142, maskMove34), (EN.Certificate.SharedKeys.v24589, maskMove35), (EN.Certificate.SharedKeys.v25228, maskMove36), (EN.Certificate.SharedKeys.v27435, maskMove37), (EN.Certificate.SharedKeys.v28296, maskMove38), (EN.Certificate.SharedKeys.v27595, maskMove39), (EN.Certificate.SharedKeys.v28418, maskMove40), (EN.Certificate.SharedKeys.v27435, maskMove41), (EN.Certificate.SharedKeys.v28296, maskMove42), (EN.Certificate.SharedKeys.v27595, maskMove43), (EN.Certificate.SharedKeys.v28418, maskMove44), (EN.Certificate.SharedKeys.v31318, maskMove45), (EN.Certificate.SharedKeys.v31358, maskMove57), (EN.Certificate.SharedKeys.v31659, maskMove47), (EN.Certificate.SharedKeys.v31708, maskMove58), (EN.Certificate.SharedKeys.v32070, maskMove66), (EN.Certificate.SharedKeys.v32106, maskMove18), (EN.Certificate.SharedKeys.v32540, maskMove19), (EN.Certificate.SharedKeys.v32575, maskMove20), (EN.Certificate.SharedKeys.v32627, maskMove21), (EN.Certificate.SharedKeys.v32693, maskMove22), (EN.Certificate.SharedKeys.v32759, maskMove23), (EN.Certificate.SharedKeys.v32837, maskMove24), (EN.Certificate.SharedKeys.v32627, maskMove25), (EN.Certificate.SharedKeys.v32693, maskMove26), (EN.Certificate.SharedKeys.v32759, maskMove27), (EN.Certificate.SharedKeys.v32837, maskMove28), (EN.Certificate.SharedKeys.v32889, maskMove29), (EN.Certificate.SharedKeys.v32947, maskMove30), (EN.Certificate.SharedKeys.v33005, maskMove31), (EN.Certificate.SharedKeys.v33074, maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex5 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (123343) 67108864, #[(⟨6, 761, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42419, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06149, maskMove0), (EN.Certificate.SharedKeys.v16540, maskMove49), (EN.Certificate.SharedKeys.v17310, maskMove50), (EN.Certificate.SharedKeys.v18658, maskMove51), (EN.Certificate.SharedKeys.v19578, maskMove52), (EN.Certificate.SharedKeys.v18659, maskMove53), (EN.Certificate.SharedKeys.v19580, maskMove54), (EN.Certificate.SharedKeys.v22938, maskMove55), (EN.Certificate.SharedKeys.v23306, maskMove56), (EN.Certificate.SharedKeys.v22132, maskMove2), (EN.Certificate.SharedKeys.v24309, maskMove4), (EN.Certificate.SharedKeys.v25893, maskMove6), (EN.Certificate.SharedKeys.v26804, maskMove8), (EN.Certificate.SharedKeys.v25895, maskMove10), (EN.Certificate.SharedKeys.v26807, maskMove12), (EN.Certificate.SharedKeys.v30471, maskMove14), (EN.Certificate.SharedKeys.v30957, maskMove16), (EN.Certificate.SharedKeys.v25145, maskMove34), (EN.Certificate.SharedKeys.v25206, maskMove36), (EN.Certificate.SharedKeys.v28291, maskMove67), (EN.Certificate.SharedKeys.v28383, maskMove40), (EN.Certificate.SharedKeys.v28298, maskMove42), (EN.Certificate.SharedKeys.v28400, maskMove44), (EN.Certificate.SharedKeys.v31360, maskMove57), (EN.Certificate.SharedKeys.v31711, maskMove58), (EN.Certificate.SharedKeys.v32109, maskMove18), (EN.Certificate.SharedKeys.v32577, maskMove20), (EN.Certificate.SharedKeys.v32694, maskMove22), (EN.Certificate.SharedKeys.v32838, maskMove24), (EN.Certificate.SharedKeys.v32695, maskMove26), (EN.Certificate.SharedKeys.v32839, maskMove28), (EN.Certificate.SharedKeys.v32948, maskMove30), (EN.Certificate.SharedKeys.v33075, maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (-353989) 67108864, #[(⟨6, 761, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06148, maskMove0), (EN.Certificate.SharedKeys.v16756, maskMove59), (EN.Certificate.SharedKeys.v17310, maskMove50), (EN.Certificate.SharedKeys.v19418, maskMove60), (EN.Certificate.SharedKeys.v19578, maskMove52), (EN.Certificate.SharedKeys.v19419, maskMove61), (EN.Certificate.SharedKeys.v19580, maskMove54), (EN.Certificate.SharedKeys.v23229, maskMove62), (EN.Certificate.SharedKeys.v23306, maskMove56), (EN.Certificate.SharedKeys.v24192, maskMove3), (EN.Certificate.SharedKeys.v24309, maskMove4), (EN.Certificate.SharedKeys.v26562, maskMove7), (EN.Certificate.SharedKeys.v26804, maskMove8), (EN.Certificate.SharedKeys.v26565, maskMove11), (EN.Certificate.SharedKeys.v26807, maskMove12), (EN.Certificate.SharedKeys.v30910, maskMove15), (EN.Certificate.SharedKeys.v30957, maskMove16), (EN.Certificate.SharedKeys.v24574, maskMove35), (EN.Certificate.SharedKeys.v25206, maskMove36), (EN.Certificate.SharedKeys.v27569, maskMove39), (EN.Certificate.SharedKeys.v28383, maskMove40), (EN.Certificate.SharedKeys.v27584, maskMove43), (EN.Certificate.SharedKeys.v28400, maskMove44), (EN.Certificate.SharedKeys.v31662, maskMove47), (EN.Certificate.SharedKeys.v31711, maskMove58), (EN.Certificate.SharedKeys.v32542, maskMove19), (EN.Certificate.SharedKeys.v32577, maskMove20), (EN.Certificate.SharedKeys.v32760, maskMove23), (EN.Certificate.SharedKeys.v32838, maskMove24), (EN.Certificate.SharedKeys.v32761, maskMove27), (EN.Certificate.SharedKeys.v32839, maskMove28), (EN.Certificate.SharedKeys.v33006, maskMove31), (EN.Certificate.SharedKeys.v33075, maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-11505) 8388608, #[(⟨6, 761, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6890, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06147, maskMove0), (EN.Certificate.SharedKeys.v18391, maskMove68), (EN.Certificate.SharedKeys.v18658, maskMove51), (EN.Certificate.SharedKeys.v19418, maskMove60), (EN.Certificate.SharedKeys.v19578, maskMove52), (EN.Certificate.SharedKeys.v22692, maskMove65), (EN.Certificate.SharedKeys.v22938, maskMove55), (EN.Certificate.SharedKeys.v23229, maskMove62), (EN.Certificate.SharedKeys.v23306, maskMove56), (EN.Certificate.SharedKeys.v25756, maskMove5), (EN.Certificate.SharedKeys.v25893, maskMove6), (EN.Certificate.SharedKeys.v26562, maskMove7), (EN.Certificate.SharedKeys.v26804, maskMove8), (EN.Certificate.SharedKeys.v30433, maskMove13), (EN.Certificate.SharedKeys.v30471, maskMove14), (EN.Certificate.SharedKeys.v30910, maskMove15), (EN.Certificate.SharedKeys.v30957, maskMove16), (EN.Certificate.SharedKeys.v27425, maskMove69), (EN.Certificate.SharedKeys.v28291, maskMove67), (EN.Certificate.SharedKeys.v27569, maskMove39), (EN.Certificate.SharedKeys.v28383, maskMove40), (EN.Certificate.SharedKeys.v31320, maskMove45), (EN.Certificate.SharedKeys.v31360, maskMove57), (EN.Certificate.SharedKeys.v31662, maskMove47), (EN.Certificate.SharedKeys.v31711, maskMove58), (EN.Certificate.SharedKeys.v32628, maskMove21), (EN.Certificate.SharedKeys.v32694, maskMove22), (EN.Certificate.SharedKeys.v32760, maskMove23), (EN.Certificate.SharedKeys.v32838, maskMove24), (EN.Certificate.SharedKeys.v32890, maskMove29), (EN.Certificate.SharedKeys.v32948, maskMove30), (EN.Certificate.SharedKeys.v33006, maskMove31), (EN.Certificate.SharedKeys.v33075, maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (51643) 4194304, #[(⟨6, 761, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 4, 5, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6890, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06146, maskMove0), (EN.Certificate.SharedKeys.v18402, maskMove70), (EN.Certificate.SharedKeys.v18659, maskMove53), (EN.Certificate.SharedKeys.v19419, maskMove61), (EN.Certificate.SharedKeys.v19580, maskMove54), (EN.Certificate.SharedKeys.v22692, maskMove65), (EN.Certificate.SharedKeys.v22938, maskMove55), (EN.Certificate.SharedKeys.v23229, maskMove62), (EN.Certificate.SharedKeys.v23306, maskMove56), (EN.Certificate.SharedKeys.v25760, maskMove9), (EN.Certificate.SharedKeys.v25895, maskMove10), (EN.Certificate.SharedKeys.v26565, maskMove11), (EN.Certificate.SharedKeys.v26807, maskMove12), (EN.Certificate.SharedKeys.v30433, maskMove13), (EN.Certificate.SharedKeys.v30471, maskMove14), (EN.Certificate.SharedKeys.v30910, maskMove15), (EN.Certificate.SharedKeys.v30957, maskMove16), (EN.Certificate.SharedKeys.v27430, maskMove41), (EN.Certificate.SharedKeys.v28298, maskMove42), (EN.Certificate.SharedKeys.v27584, maskMove43), (EN.Certificate.SharedKeys.v28400, maskMove44), (EN.Certificate.SharedKeys.v31320, maskMove45), (EN.Certificate.SharedKeys.v31360, maskMove57), (EN.Certificate.SharedKeys.v31662, maskMove47), (EN.Certificate.SharedKeys.v31711, maskMove58), (EN.Certificate.SharedKeys.v32629, maskMove25), (EN.Certificate.SharedKeys.v32695, maskMove26), (EN.Certificate.SharedKeys.v32761, maskMove27), (EN.Certificate.SharedKeys.v32839, maskMove28), (EN.Certificate.SharedKeys.v32890, maskMove29), (EN.Certificate.SharedKeys.v32948, maskMove30), (EN.Certificate.SharedKeys.v33006, maskMove31), (EN.Certificate.SharedKeys.v33075, maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (633323) 33554432, #[(⟨6, 761, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39523, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06145, maskMove0), (EN.Certificate.SharedKeys.v21779, maskMove1), (EN.Certificate.SharedKeys.v22132, maskMove2), (EN.Certificate.SharedKeys.v24192, maskMove3), (EN.Certificate.SharedKeys.v24309, maskMove4), (EN.Certificate.SharedKeys.v25756, maskMove5), (EN.Certificate.SharedKeys.v25893, maskMove6), (EN.Certificate.SharedKeys.v26562, maskMove7), (EN.Certificate.SharedKeys.v26804, maskMove8), (EN.Certificate.SharedKeys.v25760, maskMove9), (EN.Certificate.SharedKeys.v25895, maskMove10), (EN.Certificate.SharedKeys.v26565, maskMove11), (EN.Certificate.SharedKeys.v26807, maskMove12), (EN.Certificate.SharedKeys.v30433, maskMove13), (EN.Certificate.SharedKeys.v30471, maskMove14), (EN.Certificate.SharedKeys.v30910, maskMove15), (EN.Certificate.SharedKeys.v30957, maskMove16), (EN.Certificate.SharedKeys.v32073, maskMove66), (EN.Certificate.SharedKeys.v32109, maskMove18), (EN.Certificate.SharedKeys.v32542, maskMove19), (EN.Certificate.SharedKeys.v32577, maskMove20), (EN.Certificate.SharedKeys.v32628, maskMove21), (EN.Certificate.SharedKeys.v32694, maskMove22), (EN.Certificate.SharedKeys.v32760, maskMove23), (EN.Certificate.SharedKeys.v32838, maskMove24), (EN.Certificate.SharedKeys.v32629, maskMove25), (EN.Certificate.SharedKeys.v32695, maskMove26), (EN.Certificate.SharedKeys.v32761, maskMove27), (EN.Certificate.SharedKeys.v32839, maskMove28), (EN.Certificate.SharedKeys.v32890, maskMove29), (EN.Certificate.SharedKeys.v32948, maskMove30), (EN.Certificate.SharedKeys.v33006, maskMove31), (EN.Certificate.SharedKeys.v33075, maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex4 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-63019) 16777216, #[(⟨6, 761, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 41954, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42419, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06144, maskMove0), (EN.Certificate.SharedKeys.v24149, maskMove33), (EN.Certificate.SharedKeys.v25145, maskMove34), (EN.Certificate.SharedKeys.v24574, maskMove35), (EN.Certificate.SharedKeys.v25206, maskMove36), (EN.Certificate.SharedKeys.v27425, maskMove69), (EN.Certificate.SharedKeys.v28291, maskMove67), (EN.Certificate.SharedKeys.v27569, maskMove39), (EN.Certificate.SharedKeys.v28383, maskMove40), (EN.Certificate.SharedKeys.v27430, maskMove41), (EN.Certificate.SharedKeys.v28298, maskMove42), (EN.Certificate.SharedKeys.v27584, maskMove43), (EN.Certificate.SharedKeys.v28400, maskMove44), (EN.Certificate.SharedKeys.v31320, maskMove45), (EN.Certificate.SharedKeys.v31360, maskMove57), (EN.Certificate.SharedKeys.v31662, maskMove47), (EN.Certificate.SharedKeys.v31711, maskMove58), (EN.Certificate.SharedKeys.v32073, maskMove66), (EN.Certificate.SharedKeys.v32109, maskMove18), (EN.Certificate.SharedKeys.v32542, maskMove19), (EN.Certificate.SharedKeys.v32577, maskMove20), (EN.Certificate.SharedKeys.v32628, maskMove21), (EN.Certificate.SharedKeys.v32694, maskMove22), (EN.Certificate.SharedKeys.v32760, maskMove23), (EN.Certificate.SharedKeys.v32838, maskMove24), (EN.Certificate.SharedKeys.v32629, maskMove25), (EN.Certificate.SharedKeys.v32695, maskMove26), (EN.Certificate.SharedKeys.v32761, maskMove27), (EN.Certificate.SharedKeys.v32839, maskMove28), (EN.Certificate.SharedKeys.v32890, maskMove29), (EN.Certificate.SharedKeys.v32948, maskMove30), (EN.Certificate.SharedKeys.v33006, maskMove31), (EN.Certificate.SharedKeys.v33075, maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex5 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-535853) 16777216, #[(⟨6, 761, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 4, 7, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39673, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48051, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42419, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44471, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48563, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48765, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06155, maskMove0), (EN.Certificate.SharedKeys.v16541, maskMove49), (EN.Certificate.SharedKeys.v17311, maskMove50), (EN.Certificate.SharedKeys.v18660, maskMove51), (EN.Certificate.SharedKeys.v19581, maskMove52), (EN.Certificate.SharedKeys.v18660, maskMove53), (EN.Certificate.SharedKeys.v19581, maskMove54), (EN.Certificate.SharedKeys.v22939, maskMove55), (EN.Certificate.SharedKeys.v23307, maskMove56), (EN.Certificate.SharedKeys.v22130, maskMove2), (EN.Certificate.SharedKeys.v24310, maskMove4), (EN.Certificate.SharedKeys.v25894, maskMove6), (EN.Certificate.SharedKeys.v26806, maskMove8), (EN.Certificate.SharedKeys.v25894, maskMove10), (EN.Certificate.SharedKeys.v26806, maskMove12), (EN.Certificate.SharedKeys.v30472, maskMove14), (EN.Certificate.SharedKeys.v30958, maskMove16), (EN.Certificate.SharedKeys.v25146, maskMove34), (EN.Certificate.SharedKeys.v25219, maskMove36), (EN.Certificate.SharedKeys.v28299, maskMove38), (EN.Certificate.SharedKeys.v28407, maskMove40), (EN.Certificate.SharedKeys.v28299, maskMove42), (EN.Certificate.SharedKeys.v28407, maskMove44), (EN.Certificate.SharedKeys.v31361, maskMove57), (EN.Certificate.SharedKeys.v31712, maskMove58), (EN.Certificate.SharedKeys.v32110, maskMove18), (EN.Certificate.SharedKeys.v32578, maskMove20), (EN.Certificate.SharedKeys.v32696, maskMove22), (EN.Certificate.SharedKeys.v32840, maskMove24), (EN.Certificate.SharedKeys.v32696, maskMove26), (EN.Certificate.SharedKeys.v32840, maskMove28), (EN.Certificate.SharedKeys.v32949, maskMove30), (EN.Certificate.SharedKeys.v33076, maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-452715) 16777216, #[(⟨6, 761, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 4, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39921, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48113, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44471, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48625, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48766, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06154, maskMove0), (EN.Certificate.SharedKeys.v16761, maskMove59), (EN.Certificate.SharedKeys.v17311, maskMove50), (EN.Certificate.SharedKeys.v19420, maskMove60), (EN.Certificate.SharedKeys.v19581, maskMove52), (EN.Certificate.SharedKeys.v19420, maskMove61), (EN.Certificate.SharedKeys.v19581, maskMove54), (EN.Certificate.SharedKeys.v23230, maskMove62), (EN.Certificate.SharedKeys.v23307, maskMove56), (EN.Certificate.SharedKeys.v24191, maskMove3), (EN.Certificate.SharedKeys.v24310, maskMove4), (EN.Certificate.SharedKeys.v26564, maskMove7), (EN.Certificate.SharedKeys.v26806, maskMove8), (EN.Certificate.SharedKeys.v26564, maskMove11), (EN.Certificate.SharedKeys.v26806, maskMove12), (EN.Certificate.SharedKeys.v30911, maskMove15), (EN.Certificate.SharedKeys.v30958, maskMove16), (EN.Certificate.SharedKeys.v24585, maskMove35), (EN.Certificate.SharedKeys.v25219, maskMove36), (EN.Certificate.SharedKeys.v27590, maskMove39), (EN.Certificate.SharedKeys.v28407, maskMove40), (EN.Certificate.SharedKeys.v27590, maskMove43), (EN.Certificate.SharedKeys.v28407, maskMove44), (EN.Certificate.SharedKeys.v31663, maskMove47), (EN.Certificate.SharedKeys.v31712, maskMove58), (EN.Certificate.SharedKeys.v32543, maskMove19), (EN.Certificate.SharedKeys.v32578, maskMove20), (EN.Certificate.SharedKeys.v32762, maskMove23), (EN.Certificate.SharedKeys.v32840, maskMove24), (EN.Certificate.SharedKeys.v32762, maskMove27), (EN.Certificate.SharedKeys.v32840, maskMove28), (EN.Certificate.SharedKeys.v33007, maskMove31), (EN.Certificate.SharedKeys.v33076, maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06944
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows06960

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def maskMove0 : CheckedMaskMove where
  level := 4
  source := 761
  destination := 761
  witness := ⟨#[0, 1, 3, 2, 4, 5], #[0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove1 : CheckedMaskMove where
  level := 5
  source := 18905
  destination := 6890
  witness := ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove2 : CheckedMaskMove where
  level := 5
  source := 18937
  destination := 6905
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove3 : CheckedMaskMove where
  level := 5
  source := 19929
  destination := 7153
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove4 : CheckedMaskMove where
  level := 5
  source := 19961
  destination := 7157
  witness := ⟨#[0, 1, 2, 4, 5, 6, 3], #[0, 1, 2, 6, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove5 : CheckedMaskMove where
  level := 5
  source := 149977
  destination := 39665
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove6 : CheckedMaskMove where
  level := 5
  source := 150009
  destination := 39673
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove7 : CheckedMaskMove where
  level := 5
  source := 151001
  destination := 39921
  witness := ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove8 : CheckedMaskMove where
  level := 5
  source := 151033
  destination := 39923
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove9 : CheckedMaskMove where
  level := 5
  source := 543193
  destination := 43878
  witness := ⟨#[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove10 : CheckedMaskMove where
  level := 5
  source := 543225
  destination := 43885
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove11 : CheckedMaskMove where
  level := 5
  source := 544217
  destination := 44009
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove12 : CheckedMaskMove where
  level := 5
  source := 544249
  destination := 44013
  witness := ⟨#[0, 1, 2, 5, 4, 6, 3], #[0, 1, 2, 6, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove13 : CheckedMaskMove where
  level := 5
  source := 674265
  destination := 48049
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove14 : CheckedMaskMove where
  level := 5
  source := 674297
  destination := 48051
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove15 : CheckedMaskMove where
  level := 5
  source := 675289
  destination := 48113
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove16 : CheckedMaskMove where
  level := 5
  source := 675321
  destination := 48115
  witness := ⟨#[0, 1, 3, 4, 5, 6, 2], #[0, 1, 6, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove17 : CheckedMaskMove where
  level := 5
  source := 1067481
  destination := 44339
  witness := ⟨#[2, 0, 1, 6, 5, 3, 4], #[1, 2, 0, 5, 6, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove18 : CheckedMaskMove where
  level := 5
  source := 1067513
  destination := 44467
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove19 : CheckedMaskMove where
  level := 5
  source := 1068505
  destination := 44343
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove20 : CheckedMaskMove where
  level := 5
  source := 1068537
  destination := 44471
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove21 : CheckedMaskMove where
  level := 5
  source := 1198553
  destination := 48561
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove22 : CheckedMaskMove where
  level := 5
  source := 1198585
  destination := 48563
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove23 : CheckedMaskMove where
  level := 5
  source := 1199577
  destination := 48625
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove24 : CheckedMaskMove where
  level := 5
  source := 1199609
  destination := 48627
  witness := ⟨#[0, 1, 3, 4, 6, 5, 2], #[0, 1, 6, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove25 : CheckedMaskMove where
  level := 5
  source := 1591769
  destination := 48756
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove26 : CheckedMaskMove where
  level := 5
  source := 1591801
  destination := 48757
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove27 : CheckedMaskMove where
  level := 5
  source := 1592793
  destination := 48758
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove28 : CheckedMaskMove where
  level := 5
  source := 1592825
  destination := 48759
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove29 : CheckedMaskMove where
  level := 5
  source := 1722841
  destination := 48764
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove30 : CheckedMaskMove where
  level := 5
  source := 1722873
  destination := 48765
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove31 : CheckedMaskMove where
  level := 5
  source := 1723865
  destination := 48766
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove32 : CheckedMaskMove where
  level := 5
  source := 1723897
  destination := 48767
  witness := ⟨#[1, 2, 3, 4, 5, 6, 0], #[6, 0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove33 : CheckedMaskMove where
  level := 4
  source := 761
  destination := 761
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove34 : CheckedMaskMove where
  level := 5
  source := 526809
  destination := 39523
  witness := ⟨#[1, 2, 3, 4, 0, 5, 6], #[4, 0, 1, 2, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove35 : CheckedMaskMove where
  level := 5
  source := 526841
  destination := 39539
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove36 : CheckedMaskMove where
  level := 5
  source := 527833
  destination := 41955
  witness := ⟨#[0, 1, 3, 4, 2, 6, 5], #[0, 1, 4, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove37 : CheckedMaskMove where
  level := 5
  source := 527865
  destination := 41965
  witness := ⟨#[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 4, 6, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove38 : CheckedMaskMove where
  level := 5
  source := 657881
  destination := 43878
  witness := ⟨#[0, 2, 5, 1, 3, 6, 4], #[0, 3, 1, 4, 6, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove39 : CheckedMaskMove where
  level := 5
  source := 657913
  destination := 43885
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove40 : CheckedMaskMove where
  level := 5
  source := 658905
  destination := 44009
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove41 : CheckedMaskMove where
  level := 5
  source := 658937
  destination := 44013
  witness := ⟨#[0, 1, 5, 2, 4, 6, 3], #[0, 1, 3, 6, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove42 : CheckedMaskMove where
  level := 5
  source := 1575385
  destination := 48690
  witness := ⟨#[5, 2, 3, 4, 0, 1, 6], #[4, 5, 1, 2, 3, 0, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove43 : CheckedMaskMove where
  level := 5
  source := 1575417
  destination := 48691
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove44 : CheckedMaskMove where
  level := 5
  source := 1576409
  destination := 48754
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove45 : CheckedMaskMove where
  level := 5
  source := 1576441
  destination := 48755
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove46 : CheckedMaskMove where
  level := 5
  source := 1706457
  destination := 48756
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove47 : CheckedMaskMove where
  level := 5
  source := 1706489
  destination := 48757
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove48 : CheckedMaskMove where
  level := 5
  source := 1707481
  destination := 48758
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove49 : CheckedMaskMove where
  level := 5
  source := 1707513
  destination := 48759
  witness := ⟨#[1, 2, 4, 3, 5, 6, 0], #[6, 0, 1, 3, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove50 : CheckedMaskMove where
  level := 5
  source := 1051097
  destination := 41954
  witness := ⟨#[2, 1, 3, 4, 5, 0, 6], #[5, 1, 0, 2, 3, 4, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove51 : CheckedMaskMove where
  level := 5
  source := 1051129
  destination := 42419
  witness := ⟨#[0, 1, 3, 4, 6, 2, 5], #[0, 1, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove52 : CheckedMaskMove where
  level := 5
  source := 1052121
  destination := 42109
  witness := ⟨#[1, 0, 3, 4, 6, 2, 5], #[1, 0, 5, 2, 3, 6, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove53 : CheckedMaskMove where
  level := 5
  source := 1052153
  destination := 42423
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove54 : CheckedMaskMove where
  level := 5
  source := 1182169
  destination := 44339
  witness := ⟨#[2, 0, 6, 1, 5, 3, 4], #[1, 3, 0, 5, 6, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove55 : CheckedMaskMove where
  level := 5
  source := 1182201
  destination := 44467
  witness := ⟨#[0, 1, 4, 3, 6, 5, 2], #[0, 1, 6, 3, 2, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove56 : CheckedMaskMove where
  level := 5
  source := 1183193
  destination := 44343
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove57 : CheckedMaskMove where
  level := 5
  source := 1183225
  destination := 44471
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove58 : CheckedMaskMove where
  level := 5
  source := 2553
  destination := 2553
  witness := ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove59 : CheckedMaskMove where
  level := 5
  source := 3577
  destination := 3065
  witness := ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove60 : CheckedMaskMove where
  level := 5
  source := 133625
  destination := 6905
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove61 : CheckedMaskMove where
  level := 5
  source := 134649
  destination := 7157
  witness := ⟨#[0, 1, 4, 2, 5, 6, 3], #[0, 1, 3, 6, 2, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove62 : CheckedMaskMove where
  level := 5
  source := 3545
  destination := 2863
  witness := ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove63 : CheckedMaskMove where
  level := 5
  source := 134617
  destination := 7153
  witness := ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove64 : CheckedMaskMove where
  level := 5
  source := 18905
  destination := 6890
  witness := ⟨#[1, 2, 0, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 5, 6]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove65 : CheckedMaskMove where
  level := 5
  source := 1067481
  destination := 44339
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove66 : CheckedMaskMove where
  level := 5
  source := 526809
  destination := 39523
  witness := ⟨#[0, 2, 3, 4, 1, 6, 5], #[0, 4, 1, 2, 3, 6, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove67 : CheckedMaskMove where
  level := 5
  source := 1575385
  destination := 48690
  witness := ⟨#[0, 2, 3, 4, 5, 6, 1], #[0, 6, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove68 : CheckedMaskMove where
  level := 5
  source := 1182169
  destination := 44339
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove69 : CheckedMaskMove where
  level := 3
  source := 207
  destination := 207
  witness := ⟨#[0, 1, 2, 3, 4], #[0, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove70 : CheckedMaskMove where
  level := 4
  source := 8847
  destination := 761
  witness := ⟨#[1, 2, 4, 0, 3, 5], #[3, 0, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove71 : CheckedMaskMove where
  level := 4
  source := 8863
  destination := 927
  witness := ⟨#[0, 2, 4, 1, 3, 5], #[0, 3, 1, 4, 2, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove72 : CheckedMaskMove where
  level := 4
  source := 9103
  destination := 1883
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove73 : CheckedMaskMove where
  level := 4
  source := 9119
  destination := 1887
  witness := ⟨#[0, 1, 4, 2, 5, 3], #[0, 1, 3, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove74 : CheckedMaskMove where
  level := 4
  source := 10895
  destination := 5911
  witness := ⟨#[0, 1, 2, 3, 5, 4], #[0, 1, 2, 3, 5, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove75 : CheckedMaskMove where
  level := 4
  source := 10911
  destination := 5919
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove76 : CheckedMaskMove where
  level := 4
  source := 11151
  destination := 5949
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove77 : CheckedMaskMove where
  level := 4
  source := 11167
  destination := 5951
  witness := ⟨#[0, 1, 3, 4, 5, 2], #[0, 1, 5, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove78 : CheckedMaskMove where
  level := 4
  source := 25231
  destination := 1883
  witness := ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove79 : CheckedMaskMove where
  level := 4
  source := 25247
  destination := 1887
  witness := ⟨#[0, 4, 5, 1, 2, 3], #[0, 3, 4, 5, 1, 2]⟩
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
  source := 25503
  destination := 5951
  witness := ⟨#[0, 3, 5, 1, 4, 2], #[0, 3, 5, 1, 4, 2]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove82 : CheckedMaskMove where
  level := 4
  source := 27279
  destination := 5949
  witness := ⟨#[0, 5, 3, 4, 1, 2], #[0, 4, 5, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove83 : CheckedMaskMove where
  level := 4
  source := 27295
  destination := 5951
  witness := ⟨#[0, 5, 3, 4, 1, 2], #[0, 4, 5, 2, 3, 1]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove84 : CheckedMaskMove where
  level := 4
  source := 27535
  destination := 6654
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove85 : CheckedMaskMove where
  level := 4
  source := 27551
  destination := 6655
  witness := ⟨#[0, 2, 3, 4, 5, 1], #[0, 5, 1, 2, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove86 : CheckedMaskMove where
  level := 4
  source := 671
  destination := 671
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove87 : CheckedMaskMove where
  level := 4
  source := 927
  destination := 927
  witness := ⟨#[0, 1, 2, 3, 4, 5], #[0, 1, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove88 : CheckedMaskMove where
  level := 4
  source := 2719
  destination := 927
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove89 : CheckedMaskMove where
  level := 4
  source := 2975
  destination := 1887
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove90 : CheckedMaskMove where
  level := 4
  source := 17055
  destination := 927
  witness := ⟨#[0, 4, 2, 3, 1, 5], #[0, 4, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove91 : CheckedMaskMove where
  level := 4
  source := 17311
  destination := 5919
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove92 : CheckedMaskMove where
  level := 4
  source := 19103
  destination := 1887
  witness := ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove93 : CheckedMaskMove where
  level := 4
  source := 19359
  destination := 5951
  witness := ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove94 : CheckedMaskMove where
  level := 4
  source := 911
  destination := 761
  witness := ⟨#[1, 0, 2, 3, 4, 5], #[1, 0, 2, 3, 4, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove95 : CheckedMaskMove where
  level := 4
  source := 2959
  destination := 1883
  witness := ⟨#[0, 1, 2, 4, 5, 3], #[0, 1, 2, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove96 : CheckedMaskMove where
  level := 4
  source := 17295
  destination := 5911
  witness := ⟨#[0, 2, 1, 5, 3, 4], #[0, 2, 1, 4, 5, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove97 : CheckedMaskMove where
  level := 4
  source := 19343
  destination := 5949
  witness := ⟨#[0, 3, 1, 5, 4, 2], #[0, 2, 5, 1, 4, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove98 : CheckedMaskMove where
  level := 4
  source := 17039
  destination := 761
  witness := ⟨#[1, 4, 2, 3, 0, 5], #[4, 0, 2, 3, 1, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove99 : CheckedMaskMove where
  level := 4
  source := 19087
  destination := 1883
  witness := ⟨#[0, 4, 1, 5, 2, 3], #[0, 2, 4, 5, 1, 3]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove100 : CheckedMaskMove where
  level := 4
  source := 2703
  destination := 761
  witness := ⟨#[1, 2, 0, 4, 3, 5], #[2, 0, 1, 4, 3, 5]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove101 : CheckedMaskMove where
  level := 5
  source := 1051129
  destination := 42419
  witness := ⟨#[1, 0, 2, 5, 6, 3, 4], #[1, 0, 2, 5, 6, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove102 : CheckedMaskMove where
  level := 5
  source := 1067513
  destination := 44467
  witness := ⟨#[1, 0, 2, 5, 6, 4, 3], #[1, 0, 2, 6, 5, 3, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def maskMove103 : CheckedMaskMove where
  level := 5
  source := 1182201
  destination := 44467
  witness := ⟨#[1, 0, 5, 2, 6, 4, 3], #[1, 0, 3, 6, 5, 2, 4]⟩
  valid := by decide +kernel
  mask_eq := by decide +kernel

noncomputable def pattern0 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row0 : WeightedRow := ⟨mkRat (378383) 33554432, #[(⟨6, 761, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6890, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06153, maskMove0), (EN.Certificate.SharedKeys.v18403, maskMove1), (EN.Certificate.SharedKeys.v18660, maskMove2), (EN.Certificate.SharedKeys.v19420, maskMove3), (EN.Certificate.SharedKeys.v19581, maskMove4), (EN.Certificate.SharedKeys.v22693, maskMove5), (EN.Certificate.SharedKeys.v22939, maskMove6), (EN.Certificate.SharedKeys.v23230, maskMove7), (EN.Certificate.SharedKeys.v23307, maskMove8), (EN.Certificate.SharedKeys.v25759, maskMove9), (EN.Certificate.SharedKeys.v25894, maskMove10), (EN.Certificate.SharedKeys.v26564, maskMove11), (EN.Certificate.SharedKeys.v26806, maskMove12), (EN.Certificate.SharedKeys.v30434, maskMove13), (EN.Certificate.SharedKeys.v30472, maskMove14), (EN.Certificate.SharedKeys.v30911, maskMove15), (EN.Certificate.SharedKeys.v30958, maskMove16), (EN.Certificate.SharedKeys.v27432, maskMove17), (EN.Certificate.SharedKeys.v28299, maskMove18), (EN.Certificate.SharedKeys.v27590, maskMove19), (EN.Certificate.SharedKeys.v28407, maskMove20), (EN.Certificate.SharedKeys.v31321, maskMove21), (EN.Certificate.SharedKeys.v31361, maskMove22), (EN.Certificate.SharedKeys.v31663, maskMove23), (EN.Certificate.SharedKeys.v31712, maskMove24), (EN.Certificate.SharedKeys.v32630, maskMove25), (EN.Certificate.SharedKeys.v32696, maskMove26), (EN.Certificate.SharedKeys.v32762, maskMove27), (EN.Certificate.SharedKeys.v32840, maskMove28), (EN.Certificate.SharedKeys.v32891, maskMove29), (EN.Certificate.SharedKeys.v32949, maskMove30), (EN.Certificate.SharedKeys.v33007, maskMove31), (EN.Certificate.SharedKeys.v33076, maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (378383) 33554432, #[(⟨6, 761, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 4, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6890, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row2 : WeightedRow := ⟨mkRat (95995) 67108864, #[(⟨6, 761, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 4, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39523, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43885, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44009, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48049, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48764, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06152, maskMove33), (EN.Certificate.SharedKeys.v21774, maskMove34), (EN.Certificate.SharedKeys.v22130, maskMove35), (EN.Certificate.SharedKeys.v24191, maskMove36), (EN.Certificate.SharedKeys.v24310, maskMove37), (EN.Certificate.SharedKeys.v25759, maskMove9), (EN.Certificate.SharedKeys.v25894, maskMove10), (EN.Certificate.SharedKeys.v26564, maskMove11), (EN.Certificate.SharedKeys.v26806, maskMove12), (EN.Certificate.SharedKeys.v25759, maskMove38), (EN.Certificate.SharedKeys.v25894, maskMove39), (EN.Certificate.SharedKeys.v26564, maskMove40), (EN.Certificate.SharedKeys.v26806, maskMove41), (EN.Certificate.SharedKeys.v30434, maskMove13), (EN.Certificate.SharedKeys.v30472, maskMove14), (EN.Certificate.SharedKeys.v30911, maskMove15), (EN.Certificate.SharedKeys.v30958, maskMove16), (EN.Certificate.SharedKeys.v32060, maskMove42), (EN.Certificate.SharedKeys.v32110, maskMove43), (EN.Certificate.SharedKeys.v32543, maskMove44), (EN.Certificate.SharedKeys.v32578, maskMove45), (EN.Certificate.SharedKeys.v32630, maskMove25), (EN.Certificate.SharedKeys.v32696, maskMove26), (EN.Certificate.SharedKeys.v32762, maskMove27), (EN.Certificate.SharedKeys.v32840, maskMove28), (EN.Certificate.SharedKeys.v32630, maskMove46), (EN.Certificate.SharedKeys.v32696, maskMove47), (EN.Certificate.SharedKeys.v32762, maskMove48), (EN.Certificate.SharedKeys.v32840, maskMove49), (EN.Certificate.SharedKeys.v32891, maskMove29), (EN.Certificate.SharedKeys.v32949, maskMove30), (EN.Certificate.SharedKeys.v33007, maskMove31), (EN.Certificate.SharedKeys.v33076, maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex4 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row3 : WeightedRow := ⟨mkRat (-2797547) 67108864, #[(⟨6, 761, 4, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 41954, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42419, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44467, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44343, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44471, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48561, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48764, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06151, maskMove33), (EN.Certificate.SharedKeys.v24150, maskMove50), (EN.Certificate.SharedKeys.v25146, maskMove51), (EN.Certificate.SharedKeys.v24585, maskMove52), (EN.Certificate.SharedKeys.v25219, maskMove53), (EN.Certificate.SharedKeys.v27432, maskMove17), (EN.Certificate.SharedKeys.v28299, maskMove18), (EN.Certificate.SharedKeys.v27590, maskMove19), (EN.Certificate.SharedKeys.v28407, maskMove20), (EN.Certificate.SharedKeys.v27432, maskMove54), (EN.Certificate.SharedKeys.v28299, maskMove55), (EN.Certificate.SharedKeys.v27590, maskMove56), (EN.Certificate.SharedKeys.v28407, maskMove57), (EN.Certificate.SharedKeys.v31321, maskMove21), (EN.Certificate.SharedKeys.v31361, maskMove22), (EN.Certificate.SharedKeys.v31663, maskMove23), (EN.Certificate.SharedKeys.v31712, maskMove24), (EN.Certificate.SharedKeys.v32060, maskMove42), (EN.Certificate.SharedKeys.v32110, maskMove43), (EN.Certificate.SharedKeys.v32543, maskMove44), (EN.Certificate.SharedKeys.v32578, maskMove45), (EN.Certificate.SharedKeys.v32630, maskMove25), (EN.Certificate.SharedKeys.v32696, maskMove26), (EN.Certificate.SharedKeys.v32762, maskMove27), (EN.Certificate.SharedKeys.v32840, maskMove28), (EN.Certificate.SharedKeys.v32630, maskMove46), (EN.Certificate.SharedKeys.v32696, maskMove47), (EN.Certificate.SharedKeys.v32762, maskMove48), (EN.Certificate.SharedKeys.v32840, maskMove49), (EN.Certificate.SharedKeys.v32891, maskMove29), (EN.Certificate.SharedKeys.v32949, maskMove30), (EN.Certificate.SharedKeys.v33007, maskMove31), (EN.Certificate.SharedKeys.v33076, maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex5 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row4 : WeightedRow := ⟨mkRat (-1526145) 33554432, #[(⟨6, 761, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39673, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48051, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42419, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44471, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48563, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48765, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06161, maskMove33), (EN.Certificate.SharedKeys.v16542, maskMove58), (EN.Certificate.SharedKeys.v17312, maskMove59), (EN.Certificate.SharedKeys.v18661, maskMove2), (EN.Certificate.SharedKeys.v19583, maskMove4), (EN.Certificate.SharedKeys.v18661, maskMove60), (EN.Certificate.SharedKeys.v19583, maskMove61), (EN.Certificate.SharedKeys.v22940, maskMove6), (EN.Certificate.SharedKeys.v23309, maskMove8), (EN.Certificate.SharedKeys.v22133, maskMove35), (EN.Certificate.SharedKeys.v24311, maskMove37), (EN.Certificate.SharedKeys.v25897, maskMove10), (EN.Certificate.SharedKeys.v26809, maskMove12), (EN.Certificate.SharedKeys.v25897, maskMove39), (EN.Certificate.SharedKeys.v26809, maskMove41), (EN.Certificate.SharedKeys.v30473, maskMove14), (EN.Certificate.SharedKeys.v30959, maskMove16), (EN.Certificate.SharedKeys.v25148, maskMove51), (EN.Certificate.SharedKeys.v25230, maskMove53), (EN.Certificate.SharedKeys.v28302, maskMove18), (EN.Certificate.SharedKeys.v28421, maskMove20), (EN.Certificate.SharedKeys.v28302, maskMove55), (EN.Certificate.SharedKeys.v28421, maskMove57), (EN.Certificate.SharedKeys.v31364, maskMove22), (EN.Certificate.SharedKeys.v31715, maskMove24), (EN.Certificate.SharedKeys.v32111, maskMove43), (EN.Certificate.SharedKeys.v32579, maskMove45), (EN.Certificate.SharedKeys.v32697, maskMove26), (EN.Certificate.SharedKeys.v32841, maskMove28), (EN.Certificate.SharedKeys.v32697, maskMove47), (EN.Certificate.SharedKeys.v32841, maskMove49), (EN.Certificate.SharedKeys.v32950, maskMove30), (EN.Certificate.SharedKeys.v33077, maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row5 : WeightedRow := ⟨mkRat (-883297) 33554432, #[(⟨6, 761, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2863, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7157, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 39921, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48113, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44471, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48625, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48766, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06160, maskMove33), (EN.Certificate.SharedKeys.v16771, maskMove62), (EN.Certificate.SharedKeys.v17312, maskMove59), (EN.Certificate.SharedKeys.v19421, maskMove3), (EN.Certificate.SharedKeys.v19583, maskMove4), (EN.Certificate.SharedKeys.v19421, maskMove63), (EN.Certificate.SharedKeys.v19583, maskMove61), (EN.Certificate.SharedKeys.v23231, maskMove7), (EN.Certificate.SharedKeys.v23309, maskMove8), (EN.Certificate.SharedKeys.v24195, maskMove36), (EN.Certificate.SharedKeys.v24311, maskMove37), (EN.Certificate.SharedKeys.v26567, maskMove11), (EN.Certificate.SharedKeys.v26809, maskMove12), (EN.Certificate.SharedKeys.v26567, maskMove40), (EN.Certificate.SharedKeys.v26809, maskMove41), (EN.Certificate.SharedKeys.v30914, maskMove15), (EN.Certificate.SharedKeys.v30959, maskMove16), (EN.Certificate.SharedKeys.v24592, maskMove52), (EN.Certificate.SharedKeys.v25230, maskMove53), (EN.Certificate.SharedKeys.v27598, maskMove19), (EN.Certificate.SharedKeys.v28421, maskMove20), (EN.Certificate.SharedKeys.v27598, maskMove56), (EN.Certificate.SharedKeys.v28421, maskMove57), (EN.Certificate.SharedKeys.v31666, maskMove23), (EN.Certificate.SharedKeys.v31715, maskMove24), (EN.Certificate.SharedKeys.v32544, maskMove44), (EN.Certificate.SharedKeys.v32579, maskMove45), (EN.Certificate.SharedKeys.v32763, maskMove27), (EN.Certificate.SharedKeys.v32841, maskMove28), (EN.Certificate.SharedKeys.v32763, maskMove48), (EN.Certificate.SharedKeys.v32841, maskMove49), (EN.Certificate.SharedKeys.v33008, maskMove31), (EN.Certificate.SharedKeys.v33077, maskMove32)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex1 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row6 : WeightedRow := ⟨mkRat (-507163) 67108864, #[(⟨6, 761, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6890, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06159, maskMove0), (EN.Certificate.SharedKeys.v18397, maskMove64), (EN.Certificate.SharedKeys.v18661, maskMove2), (EN.Certificate.SharedKeys.v19421, maskMove3), (EN.Certificate.SharedKeys.v19583, maskMove4), (EN.Certificate.SharedKeys.v22694, maskMove5), (EN.Certificate.SharedKeys.v22940, maskMove6), (EN.Certificate.SharedKeys.v23231, maskMove7), (EN.Certificate.SharedKeys.v23309, maskMove8), (EN.Certificate.SharedKeys.v25758, maskMove9), (EN.Certificate.SharedKeys.v25897, maskMove10), (EN.Certificate.SharedKeys.v26567, maskMove11), (EN.Certificate.SharedKeys.v26809, maskMove12), (EN.Certificate.SharedKeys.v30437, maskMove13), (EN.Certificate.SharedKeys.v30473, maskMove14), (EN.Certificate.SharedKeys.v30914, maskMove15), (EN.Certificate.SharedKeys.v30959, maskMove16), (EN.Certificate.SharedKeys.v27438, maskMove65), (EN.Certificate.SharedKeys.v28302, maskMove18), (EN.Certificate.SharedKeys.v27598, maskMove19), (EN.Certificate.SharedKeys.v28421, maskMove20), (EN.Certificate.SharedKeys.v31324, maskMove21), (EN.Certificate.SharedKeys.v31364, maskMove22), (EN.Certificate.SharedKeys.v31666, maskMove23), (EN.Certificate.SharedKeys.v31715, maskMove24), (EN.Certificate.SharedKeys.v32631, maskMove25), (EN.Certificate.SharedKeys.v32697, maskMove26), (EN.Certificate.SharedKeys.v32763, maskMove27), (EN.Certificate.SharedKeys.v32841, maskMove28), (EN.Certificate.SharedKeys.v32892, maskMove29), (EN.Certificate.SharedKeys.v32950, maskMove30), (EN.Certificate.SharedKeys.v33008, maskMove31), (EN.Certificate.SharedKeys.v33077, maskMove32)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex2 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-507163) 67108864, #[(⟨6, 761, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6890, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7153, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39665, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39921, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44009, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48049, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44343, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48758, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48764, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row8 : WeightedRow := ⟨mkRat (-156839) 67108864, #[(⟨6, 761, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39523, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41955, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43878, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 43885, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44009, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44013, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48049, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48113, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48764, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06158, maskMove33), (EN.Certificate.SharedKeys.v21780, maskMove66), (EN.Certificate.SharedKeys.v22133, maskMove35), (EN.Certificate.SharedKeys.v24195, maskMove36), (EN.Certificate.SharedKeys.v24311, maskMove37), (EN.Certificate.SharedKeys.v25758, maskMove9), (EN.Certificate.SharedKeys.v25897, maskMove10), (EN.Certificate.SharedKeys.v26567, maskMove11), (EN.Certificate.SharedKeys.v26809, maskMove12), (EN.Certificate.SharedKeys.v25758, maskMove38), (EN.Certificate.SharedKeys.v25897, maskMove39), (EN.Certificate.SharedKeys.v26567, maskMove40), (EN.Certificate.SharedKeys.v26809, maskMove41), (EN.Certificate.SharedKeys.v30437, maskMove13), (EN.Certificate.SharedKeys.v30473, maskMove14), (EN.Certificate.SharedKeys.v30914, maskMove15), (EN.Certificate.SharedKeys.v30959, maskMove16), (EN.Certificate.SharedKeys.v32074, maskMove67), (EN.Certificate.SharedKeys.v32111, maskMove43), (EN.Certificate.SharedKeys.v32544, maskMove44), (EN.Certificate.SharedKeys.v32579, maskMove45), (EN.Certificate.SharedKeys.v32631, maskMove25), (EN.Certificate.SharedKeys.v32697, maskMove26), (EN.Certificate.SharedKeys.v32763, maskMove27), (EN.Certificate.SharedKeys.v32841, maskMove28), (EN.Certificate.SharedKeys.v32631, maskMove46), (EN.Certificate.SharedKeys.v32697, maskMove47), (EN.Certificate.SharedKeys.v32763, maskMove48), (EN.Certificate.SharedKeys.v32841, maskMove49), (EN.Certificate.SharedKeys.v32892, maskMove29), (EN.Certificate.SharedKeys.v32950, maskMove30), (EN.Certificate.SharedKeys.v33008, maskMove31), (EN.Certificate.SharedKeys.v33077, maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex4 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  replayPatternAt 4 ⟨761, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row9 : WeightedRow := ⟨mkRat (742979) 67108864, #[(⟨6, 761, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 41954, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42419, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42109, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44467, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44343, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44471, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48561, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48625, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48690, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48754, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48757, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48758, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48759, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48764, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06157, maskMove33), (EN.Certificate.SharedKeys.v24152, maskMove50), (EN.Certificate.SharedKeys.v25148, maskMove51), (EN.Certificate.SharedKeys.v24592, maskMove52), (EN.Certificate.SharedKeys.v25230, maskMove53), (EN.Certificate.SharedKeys.v27438, maskMove65), (EN.Certificate.SharedKeys.v28302, maskMove18), (EN.Certificate.SharedKeys.v27598, maskMove19), (EN.Certificate.SharedKeys.v28421, maskMove20), (EN.Certificate.SharedKeys.v27438, maskMove68), (EN.Certificate.SharedKeys.v28302, maskMove55), (EN.Certificate.SharedKeys.v27598, maskMove56), (EN.Certificate.SharedKeys.v28421, maskMove57), (EN.Certificate.SharedKeys.v31324, maskMove21), (EN.Certificate.SharedKeys.v31364, maskMove22), (EN.Certificate.SharedKeys.v31666, maskMove23), (EN.Certificate.SharedKeys.v31715, maskMove24), (EN.Certificate.SharedKeys.v32074, maskMove67), (EN.Certificate.SharedKeys.v32111, maskMove43), (EN.Certificate.SharedKeys.v32544, maskMove44), (EN.Certificate.SharedKeys.v32579, maskMove45), (EN.Certificate.SharedKeys.v32631, maskMove25), (EN.Certificate.SharedKeys.v32697, maskMove26), (EN.Certificate.SharedKeys.v32763, maskMove27), (EN.Certificate.SharedKeys.v32841, maskMove28), (EN.Certificate.SharedKeys.v32631, maskMove46), (EN.Certificate.SharedKeys.v32697, maskMove47), (EN.Certificate.SharedKeys.v32763, maskMove48), (EN.Certificate.SharedKeys.v32841, maskMove49), (EN.Certificate.SharedKeys.v32892, maskMove29), (EN.Certificate.SharedKeys.v32950, maskMove30), (EN.Certificate.SharedKeys.v33008, maskMove31), (EN.Certificate.SharedKeys.v33077, maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex5 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row10 : WeightedRow := ⟨mkRat (-1465389) 67108864, #[(⟨5, 207, 0, 0, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 207, 0, 0, #[0, 0, 0, 2, 0]⟩, -1), (⟨6, 761, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1887, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1887, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5949, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5951, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 5919, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6654, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 6655, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02425, maskMove69), (EN.Certificate.SharedKeys.v06168, maskMove70), (EN.Certificate.SharedKeys.v07329, maskMove71), (EN.Certificate.SharedKeys.v09616, maskMove72), (EN.Certificate.SharedKeys.v10055, maskMove73), (EN.Certificate.SharedKeys.v12338, maskMove74), (EN.Certificate.SharedKeys.v12447, maskMove75), (EN.Certificate.SharedKeys.v12832, maskMove76), (EN.Certificate.SharedKeys.v13141, maskMove77), (EN.Certificate.SharedKeys.v09671, maskMove78), (EN.Certificate.SharedKeys.v10143, maskMove79), (EN.Certificate.SharedKeys.v12879, maskMove80), (EN.Certificate.SharedKeys.v13238, maskMove81), (EN.Certificate.SharedKeys.v12931, maskMove82), (EN.Certificate.SharedKeys.v13290, maskMove83), (EN.Certificate.SharedKeys.v14493, maskMove84), (EN.Certificate.SharedKeys.v14554, maskMove85)]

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
  replayPatternAt 3 ⟨207, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row11 : WeightedRow := ⟨mkRat (-47295) 33554432, #[(⟨5, 207, 0, 0, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 207, 0, 0, #[1, 0, 0, 1, 0]⟩, -1), (⟨6, 671, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 927, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5919, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02433, maskMove69), (EN.Certificate.SharedKeys.v04855, maskMove86), (EN.Certificate.SharedKeys.v07299, maskMove87), (EN.Certificate.SharedKeys.v07326, maskMove88), (EN.Certificate.SharedKeys.v10053, maskMove89), (EN.Certificate.SharedKeys.v07329, maskMove71), (EN.Certificate.SharedKeys.v10055, maskMove73), (EN.Certificate.SharedKeys.v12447, maskMove75), (EN.Certificate.SharedKeys.v13141, maskMove77), (EN.Certificate.SharedKeys.v07359, maskMove90), (EN.Certificate.SharedKeys.v12472, maskMove91), (EN.Certificate.SharedKeys.v10139, maskMove92), (EN.Certificate.SharedKeys.v13234, maskMove93), (EN.Certificate.SharedKeys.v10143, maskMove79), (EN.Certificate.SharedKeys.v13238, maskMove81), (EN.Certificate.SharedKeys.v13290, maskMove83), (EN.Certificate.SharedKeys.v14554, maskMove85)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row12 : WeightedRow := ⟨mkRat (-618299) 33554432, #[(⟨5, 207, 0, 0, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 207, 0, 0, #[0, 1, 0, 1, 0]⟩, -1), (⟨6, 761, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 927, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02429, maskMove69), (EN.Certificate.SharedKeys.v06072, maskMove94), (EN.Certificate.SharedKeys.v07299, maskMove87), (EN.Certificate.SharedKeys.v09614, maskMove95), (EN.Certificate.SharedKeys.v10053, maskMove89), (EN.Certificate.SharedKeys.v09616, maskMove72), (EN.Certificate.SharedKeys.v10055, maskMove73), (EN.Certificate.SharedKeys.v12832, maskMove76), (EN.Certificate.SharedKeys.v13141, maskMove77), (EN.Certificate.SharedKeys.v12373, maskMove96), (EN.Certificate.SharedKeys.v12472, maskMove91), (EN.Certificate.SharedKeys.v12875, maskMove97), (EN.Certificate.SharedKeys.v13234, maskMove93), (EN.Certificate.SharedKeys.v12879, maskMove80), (EN.Certificate.SharedKeys.v13238, maskMove81), (EN.Certificate.SharedKeys.v14493, maskMove84), (EN.Certificate.SharedKeys.v14554, maskMove85)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex1 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row13 : WeightedRow := ⟨mkRat (-84023) 67108864, #[(⟨5, 207, 0, 0, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 207, 0, 0, #[0, 0, 0, 1, 1]⟩, -1), (⟨6, 761, 7, 7, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1883, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 927, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 1887, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5911, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 5919, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 1883, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02424, maskMove69), (EN.Certificate.SharedKeys.v06192, maskMove98), (EN.Certificate.SharedKeys.v07359, maskMove90), (EN.Certificate.SharedKeys.v12373, maskMove96), (EN.Certificate.SharedKeys.v12472, maskMove91), (EN.Certificate.SharedKeys.v09667, maskMove99), (EN.Certificate.SharedKeys.v10139, maskMove92), (EN.Certificate.SharedKeys.v12875, maskMove97), (EN.Certificate.SharedKeys.v13234, maskMove93), (EN.Certificate.SharedKeys.v09671, maskMove78), (EN.Certificate.SharedKeys.v10143, maskMove79), (EN.Certificate.SharedKeys.v12879, maskMove80), (EN.Certificate.SharedKeys.v13238, maskMove81), (EN.Certificate.SharedKeys.v12931, maskMove82), (EN.Certificate.SharedKeys.v13290, maskMove83), (EN.Certificate.SharedKeys.v14493, maskMove84), (EN.Certificate.SharedKeys.v14554, maskMove85)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex4 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  replayPatternAt 3 ⟨207, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row14 : WeightedRow := ⟨mkRat (-3045205) 67108864, #[(⟨5, 207, 0, 0, #[0, 0, 0, 1, 0]⟩, 1), (⟨5, 207, 0, 0, #[0, 0, 1, 1, 0]⟩, -1), (⟨6, 761, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5911, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 927, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5919, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1883, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1883, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5949, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 1887, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 5951, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5949, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6654, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 5951, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨6, 6655, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, -1)]⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v02426, maskMove69), (EN.Certificate.SharedKeys.v06164, maskMove100), (EN.Certificate.SharedKeys.v07326, maskMove88), (EN.Certificate.SharedKeys.v09614, maskMove95), (EN.Certificate.SharedKeys.v10053, maskMove89), (EN.Certificate.SharedKeys.v12338, maskMove74), (EN.Certificate.SharedKeys.v12447, maskMove75), (EN.Certificate.SharedKeys.v12832, maskMove76), (EN.Certificate.SharedKeys.v13141, maskMove77), (EN.Certificate.SharedKeys.v09667, maskMove99), (EN.Certificate.SharedKeys.v10139, maskMove92), (EN.Certificate.SharedKeys.v12875, maskMove97), (EN.Certificate.SharedKeys.v13234, maskMove93), (EN.Certificate.SharedKeys.v12931, maskMove82), (EN.Certificate.SharedKeys.v13290, maskMove83), (EN.Certificate.SharedKeys.v14493, maskMove84), (EN.Certificate.SharedKeys.v14554, maskMove85)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00207.vertex2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  replayPatternAt 4 ⟨761, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

noncomputable def row15 : WeightedRow := ⟨mkRat (-7775) 4194304, #[(⟨6, 761, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 761, 5, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2553, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3065, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6905, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7157, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39673, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39539, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 41965, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43885, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44013, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48051, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48115, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42419, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42423, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44467, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44471, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48563, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48691, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48755, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48757, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(EN.Certificate.SharedKeys.v06168, maskMove33), (EN.Certificate.SharedKeys.v16543, maskMove58), (EN.Certificate.SharedKeys.v17313, maskMove59), (EN.Certificate.SharedKeys.v18663, maskMove2), (EN.Certificate.SharedKeys.v19584, maskMove4), (EN.Certificate.SharedKeys.v18668, maskMove60), (EN.Certificate.SharedKeys.v19595, maskMove61), (EN.Certificate.SharedKeys.v22942, maskMove6), (EN.Certificate.SharedKeys.v23315, maskMove8), (EN.Certificate.SharedKeys.v22141, maskMove35), (EN.Certificate.SharedKeys.v24313, maskMove37), (EN.Certificate.SharedKeys.v25899, maskMove10), (EN.Certificate.SharedKeys.v26811, maskMove12), (EN.Certificate.SharedKeys.v25910, maskMove39), (EN.Certificate.SharedKeys.v26829, maskMove41), (EN.Certificate.SharedKeys.v30474, maskMove14), (EN.Certificate.SharedKeys.v30964, maskMove16), (EN.Certificate.SharedKeys.v25142, maskMove101), (EN.Certificate.SharedKeys.v25201, maskMove53), (EN.Certificate.SharedKeys.v28287, maskMove102), (EN.Certificate.SharedKeys.v28378, maskMove20), (EN.Certificate.SharedKeys.v28296, maskMove103), (EN.Certificate.SharedKeys.v28397, maskMove57), (EN.Certificate.SharedKeys.v31365, maskMove22), (EN.Certificate.SharedKeys.v31720, maskMove24), (EN.Certificate.SharedKeys.v32121, maskMove43), (EN.Certificate.SharedKeys.v32580, maskMove45), (EN.Certificate.SharedKeys.v32698, maskMove26), (EN.Certificate.SharedKeys.v32842, maskMove28), (EN.Certificate.SharedKeys.v32702, maskMove47), (EN.Certificate.SharedKeys.v32846, maskMove49), (EN.Certificate.SharedKeys.v32951, maskMove30), (EN.Certificate.SharedKeys.v33078, maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00761.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows06960
end
